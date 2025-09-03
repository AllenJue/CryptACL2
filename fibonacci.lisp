;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; File: fib_iter_no_pairs.lisp
;; Purpose: Prove tail-recursive fib (no pairs) equals recursive fib.
;; Strategy:
;;  - handle n=0 and n=1 as separate simple lemmas
;;  - prove general invariant for n >= 2:
;;      fib-iter-helper(n,a,b) = a * fib(n-1) + b * fib(n)
;;    (this avoids fib(-1) because n >= 2)
;;  - specialize (a 0 b 1) to get fib-iter(n) = fib(n)
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
(include-book "arithmetic-5/top" :dir :system)

(in-package "ACL2")

;; 1) naive recursive fib (for n >= 0)
(defun fib (n)
  (if (zp n)
      0
    (if (= n 1)
        1
      (+ (fib (- n 1)) (fib (- n 2))))))

;; 2) tail-recursive helper and wrapper (no pairs)
(defun fib-iter-helper (n a b)
  (if (zp n)
      a
    (fib-iter-helper (- n 1) b (+ a b))))

(defun fib-iter (n)
  (fib-iter-helper n 0 1))

;; 3) small base lemmas to avoid negative indices

(defthm fib-iter-helper-zero
  (equal (fib-iter-helper 0 a b) a)
  :hints (("Goal" :in-theory (enable fib-iter-helper))))

(defthm fib-iter-helper-one
  (equal (fib-iter-helper 1 a b) b)
  :hints (("Goal" :in-theory (enable fib-iter-helper)))
  ;; Quick manual proof: fib-iter-helper 1 a b => fib-iter-helper 0 b (a+b) => b
  )

;; 4) main general invariant for n >= 2
;;     fib-iter-helper(n,a,b) = a * fib(n-1) + b * fib(n)
;; we restrict to (>= n 2) so fib(-1) never appears.
(defthm fib-iter-helper-general-n>=2
  (implies (and (natp n) (>= n 2) (integerp a) (integerp b))
           (equal (fib-iter-helper n a b)
                  (+ (* a (fib (- n 1)))
                     (* b (fib n)))))
  :hints (("Goal"
           ;; Induct using the recursion of fib-iter-helper.
           ;; This causes induction on n following the helper's recursion.
           :induct (fib-iter-helper n a b)
           ;; small hint to allow rewriting by definitions
           :in-theory (enable fib fib-iter-helper fib-iter-helper-zero fib-iter-helper-one))))

;; 5) specialization: for n >= 2, (a 0 b 1) gives fib-iter-helper n 0 1 = fib n
(defthm fib-iter-helper-special-n>=2
  (implies (and (natp n) (>= n 2))
           (equal (fib-iter-helper n 0 1)
                  (fib n)))
  :hints (("Goal"
           :use ((:instance fib-iter-helper-general-n>=2 (a 0) (b 1)))
           :in-theory (enable fib fib-iter-helper))))

;; 6) n = 0 and n = 1 for fib-iter (wrapper)
(defthm fib-iter-zero
  (equal (fib-iter 0) (fib 0))
  :hints (("Goal" :in-theory (enable fib-iter fib-iter-helper))))

(defthm fib-iter-one
  (equal (fib-iter 1) (fib 1))
  :hints (("Goal" :in-theory (enable fib-iter fib-iter-helper))))

;; 7) main theorem: cover all n >= 0
(defthm fib-iter-equal-fib
  (implies (natp n)
           (equal (fib-iter n) (fib n)))
  :hints (("Goal"
           ;; induction on n is fine; for the step n>=2 we have the special lemma.
           :use ((:instance fib-iter-helper-special-n>=2 (n n))))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; End of file
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
