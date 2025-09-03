# Cryptographic Function Framework in ACL2

A general framework for proving the invertibility of symmetric cryptographic functions that operate in rounds.

## What This Is

This project demonstrates a reusable approach to proving that cryptographic algorithms like TEA, AES, DES, etc. are invertible. Instead of proving each algorithm separately, we prove once that any invertible step function can be wrapped to create an invertible multi-round algorithm.

## The Problem

Traditional cryptographic proofs often have exponential complexity because they call recursive functions multiple times in the body. This makes them difficult or cumbersome to prove in theorem provers.

## The Solution

A general framework that:
1. **Separates concerns**: Step functions vs. wrapper functions
2. **Proves once, applies everywhere**: Functional instantiation for any algorithm
3. **Incorporates LLMs for Automation**: Given a few examples, LLMs may be able to recreate this in a few-shot setting.

## Current Status

- ✅ Simple +1/-1 step functions as proof of concept
- ✅ Wrapper functions that apply steps n times
- ✅ Proof that the framework preserves invertibility
- 🔄 Ready to apply to TEA (Tiny Encryption Algorithm)
- 🔄 Extensible to AES, DES, Blowfish, etc.

## Files

- `crypto.lisp` - The general framework and simple examples
- `tea.lisp` - TEA implementation (to be refactored)
<!-- - `factorial.lisp`, `fibonacci.lisp` - Other ACL2 examples -->

## Goal

Create a general, reusable proof that any invertible cryptographic step function can be wrapped to create an invertible multi-round algorithm, then apply it to real cryptographic algorithms like TEA.

## Author

Allen Jue (mrallenjue@utexas.edu)
