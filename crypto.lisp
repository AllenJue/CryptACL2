;; General Framework for Symmetric Cryptographic Functions
;; 
;; This file demonstrates a general approach to proving the invertibility
;; of cryptographic functions that operate in rounds. The key insight is
;; to separate the step function from the wrapper that applies it n times.
;;
;; Author: Allen Jue (mrallenjue@utexas.edu)
;;

(include-book "arithmetic-5/top" :dir :system)
(include-book "tools/def-functional-instance" :dir :system)

;; ============================================================================
;; SIMPLE EXAMPLE: +1 and -1 as obviously invertible step functions
;; ============================================================================

;; Simple step function: add 1 to a value
(defund add-one-step (val key)
  (declare (xargs :guard (and (integerp val) (integerp key))))
  (+ val key))

;; Simple step function: subtract 1 from a value  
(defund subtract-one-step (val key)
  (declare (xargs :guard (and (integerp val) (integerp key))))
  (- val key))

;; Prove that these step functions are invertible
(defthm add-one-subtract-one-invertible
  (implies (and (integerp val) (integerp key))
           (equal (subtract-one-step (add-one-step val key) key)
                  val))
  :hints (("Goal" :in-theory (enable add-one-step subtract-one-step))))

(defthm subtract-one-add-one-invertible
  (implies (and (integerp val) (integerp key))
           (equal (add-one-step (subtract-one-step val key) key)
                  val))
  :hints (("Goal" :in-theory (enable add-one-step subtract-one-step))))

(defthm add-one-step-is-integerp
  (implies (and (integerp val) (integerp key))
           (integerp (add-one-step val key)))
  :hints (("Goal" :in-theory (enable add-one-step))))

(defthm subtract-one-step-is-integerp
  (implies (and (integerp val) (integerp key))
           (integerp (subtract-one-step val key)))
  :hints (("Goal" :in-theory (enable subtract-one-step))))
;; ============================================================================
;; WRAPPER FUNCTIONS THAT APPLY STEP FUNCTIONS N TIMES
;; ============================================================================

;; Wrapper that applies add-one-step n times
;; Structure: step(step(step(...step(val)...)))
(defun encrypt-wrapper (val key n)
  (declare (xargs :guard (and (natp n) (integerp val) (integerp key))
                  :verify-guards nil))
  (if (zp n)
      val
    (add-one-step (encrypt-wrapper val key (1- n)) key)))

;; Wrapper that applies subtract-one-step n times
;; Structure: step(step(step(...step(val)...)))
(defun decrypt-wrapper (val key n)
  (declare (xargs :guard (and (natp n) (integerp val) (integerp key))
                  :verify-guards nil))
  (if (zp n)
      val
    (decrypt-wrapper (subtract-one-step val key) key (1- n))))

;; Lemma: encrypt-wrapper preserves integer type
(defthm encrypt-wrapper-integerp
  (implies (and (integerp val)
                (integerp key)
                (natp n))
           (integerp (encrypt-wrapper val key n)))
  :hints (("Goal" :induct (encrypt-wrapper val key n))))

;; Lemma: decrypt-wrapper preserves integer type
(defthm decrypt-wrapper-integerp
  (implies (and (integerp val)
                (integerp key)
                (natp n))
           (integerp (decrypt-wrapper val key n)))
  :hints (("Goal" :induct (decrypt-wrapper val key n))))

(verify-guards encrypt-wrapper)
(verify-guards decrypt-wrapper)

;; ============================================================================
;; KEY LEMMAS: UNWRAPPING THE WRAPPERS
;; ============================================================================

;; Lemma: You can pull the step function out of the wrapper
;; This shows that encrypt-wrapper(val, key, n+1) = add-one-step(encrypt-wrapper(val, key, n), key)
(defthm encrypt-wrapper-step-pullout
  (implies (and (integerp val)
                (integerp key)
                (natp n)
                (not (zp n)))
           (equal (encrypt-wrapper val key n)
                  (add-one-step (encrypt-wrapper val key (1- n)) key))))

;; Lemma: You can pull the step function out of the wrapper  
;; This shows that decrypt-wrapper(val, key, n+1) = decrypt-wrapper(subtract-one-step(val, key), n)
(defthm decrypt-wrapper-step-pullout
  (implies (and (integerp val)
                (integerp key)
                (natp n)
                (not (zp n)))
           (equal (decrypt-wrapper val key n)
                  (decrypt-wrapper (subtract-one-step val key) key (1- n)))))

;; ============================================================================
;; PROVING THE WRAPPERS ARE INVERTIBLE
;; ============================================================================

;; The key theorem: n rounds of encryption followed by n rounds of decryption
;; returns the original value
(defthm add-subtract-crypto-invertible
  (implies (and (integerp val)
                (integerp key)
                (natp n))
           (equal (decrypt-wrapper (encrypt-wrapper val key n) key n)
                  val))
  :hints (("Goal" :induct (encrypt-wrapper val key n))))

;; ============================================================================
;; TOP-LEVEL WRAPPER FUNCTIONS (KEY ABSTRACTED AWAY)
;; ============================================================================

;; Top-level encryption wrapper that uses the test key
(defun encrypt-n-rounds (val n)
  (declare (xargs :guard (and (integerp val) (natp n))))
  (encrypt-wrapper val *test-key* n))

;; Top-level decryption wrapper that uses the test key
(defun decrypt-n-rounds (val n)
  (declare (xargs :guard (and (integerp val) (natp n))))
  (decrypt-wrapper val *test-key* n))

;; ============================================================================
;; PROVING THE TOP-LEVEL WRAPPERS ARE INVERTIBLE
;; ============================================================================

;; The key theorem: n rounds of encryption followed by n rounds of decryption
;; returns the original value, now with the key abstracted away
(defthm top-level-crypto-invertible
  (implies (and (integerp val)
                (natp n))
           (equal (decrypt-n-rounds (encrypt-n-rounds val n) n)
                  val))
  :hints (("Goal" :induct (encrypt-n-rounds val n))))

;; ============================================================================
;; CONCRETE TEST CASES WITH 0xCAFEBABE KEY
;; ============================================================================

;; Test key: 0xCAFEBABE (3405691582 in decimal)
(defconst *test-key* #xCAFEBABE)

;; Test Case 1: Single round encryption/decryption
(defthm test-case-1-single-round
  (let* ((plaintext #x12345678)
         (encrypted (encrypt-wrapper plaintext *test-key* 1))
         (decrypted (decrypt-wrapper encrypted *test-key* 1)))
    (equal decrypted plaintext))
  :hints (("Goal" :in-theory (enable encrypt-wrapper decrypt-wrapper))))

;; Test Case 2: Multiple rounds (16 rounds like TEA)
(defthm test-case-2-sixteen-rounds
  (let* ((plaintext #xDEADBEEF)
         (encrypted (encrypt-wrapper plaintext *test-key* 16))
         (decrypted (decrypt-wrapper encrypted *test-key* 16)))
    (equal decrypted plaintext))
  :hints (("Goal" :in-theory (enable encrypt-wrapper decrypt-wrapper))))

;; Test Case 3: Zero rounds (should return original value)
(defthm test-case-3-zero-rounds
  (let* ((plaintext #xABCD1234)
         (encrypted (encrypt-wrapper plaintext *test-key* 0))
         (decrypted (decrypt-wrapper encrypted *test-key* 0)))
    (and (equal encrypted plaintext)
         (equal decrypted plaintext)))
  :hints (("Goal" :in-theory (enable encrypt-wrapper decrypt-wrapper))))

;; Test Case 4: Show that encryption actually changes the value
(defthm test-case-4-encryption-changes-value
  (not (equal #x11111111 (add-one-step #x11111111 *test-key*)))
  :hints (("Goal" :in-theory (enable add-one-step))))

;; Test Case 5: Show the actual values for debugging
;; This demonstrates the step-by-step process
(defthm test-case-5-step-by-step
  (and (equal (add-one-step #x00000000 *test-key*) #xCAFEBABE)        ; 0 + 0xCAFEBABE
       (equal (add-one-step #xCAFEBABE *test-key*) #x195FD757C)      ; 0xCAFEBABE + 0xCAFEBABE
       (equal (add-one-step #x195FD757C *test-key*) #x260FC303A))       ; 0x195FD757C + 0xCAFEBABE
       :hints (("Goal" :in-theory (enable add-one-step))))
  

;; ============================================================================
;; SIMPLIFIED TEST CASES USING TOP-LEVEL WRAPPERS
;; ============================================================================

;; Test Case 6: Show that the top-level wrappers work
(defthm test-case-6-top-level-wrappers
  (let* ((plaintext #x12345678)
         (encrypted (encrypt-n-rounds plaintext 1))
         (decrypted (decrypt-n-rounds encrypted 1)))
    (equal decrypted plaintext))
  :hints (("Goal" :in-theory (enable encrypt-n-rounds decrypt-n-rounds))))

;; Test Case 7: Multiple rounds with top-level wrappers
(defthm test-case-7-top-level-multiple-rounds
  (let* ((plaintext #xDEADBEEF)
         (encrypted (encrypt-n-rounds plaintext 16))
         (decrypted (decrypt-n-rounds encrypted 16)))
    (equal decrypted plaintext))
  :hints (("Goal" :in-theory (enable encrypt-n-rounds decrypt-n-rounds))))

;; ============================================================================
;; GENERAL FRAMEWORK THEOREM
;; ============================================================================

;; Now we can use def-functional-instance to create a general framework theorem
;; that works with any invertible step functions

;; (def-functional-instance crypto-framework-invertible
;;   simple-crypto-invertible
;;   ((add-one-step enc-step)
;;    (subtract-one-step dec-step)
;;    (simple-encrypt crypto-encrypt-wrapper)
;;    (simple-decrypt crypto-decrypt-wrapper)))

;; ============================================================================
;; KEY INSIGHTS
;; ============================================================================

;; This framework provides:
;; 1. LINEAR COMPLEXITY: O(n) instead of exponential
;; 2. MODULAR DESIGN: Step functions can be swapped out easily
;; 3. REUSABLE: Same wrapper works for any invertible step functions
;; 4. EASY TO PROVE: Single recursive call makes induction simple
