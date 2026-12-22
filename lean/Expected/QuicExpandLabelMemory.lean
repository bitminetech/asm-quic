import Expected.QuicHkdfExtractStack
import Reference.QuicExpandLabel

namespace Quic.ExpandLabel
open Quic.HkdfExtract (Addr atByte within)

structure Args where
  secret : Addr
  label : Addr
  labelLen : Addr
  context : Addr
  contextLen : Addr
  length : Addr
  dst : Addr

abbrev Reader := Addr → BitVec 8

def collect (read : Reader) (a : Addr) (len : Nat) : List UInt8 :=
  (List.range len).map fun i => UInt8.ofBitVec (read (atByte a i))

def input (p : Args) (read : Reader) : Input :=
  ⟨collect read p.secret 32,collect read p.label p.labelLen.toNat,
    collect read p.context p.contextLen.toNat,p.length.toNat⟩

structure Span (low : Addr) (size : Nat) (a : Addr) (len : Nat) : Prop where
  bound : a.toNat + len ≤ 2^64
  apart : ∀ p, within a len p → ¬ within low size p

/-- All three source spans are consumed before the output copy.
They may overlap one another and the output. -/
structure Buffers (low : Addr) (size : Nat) (p : Args) : Prop where
  labelLen : p.labelLen.toNat ≤ 32
  contextLen : p.contextLen.toNat ≤ 32
  length : p.length.toNat ≤ 64
  secret : Span low size p.secret 32
  label : Span low size p.label p.labelLen.toNat
  context : Span low size p.context p.contextLen.toNat
  output : Span low size p.dst p.length.toNat

def Answer (p : Args) (before after : Reader) : Prop :=
  ∀ i < p.length.toNat, (reference (input p before))[i]? =
    some (UInt8.ofBitVec (after (atByte p.dst i)))

def Post (low : Addr) (n : Nat) (p : Args) (before after : Reader) : Prop :=
  Answer p before after ∧
    ∀ a, ¬ within low n a → ¬ within p.dst p.length.toNat a → after a = before a

end Quic.ExpandLabel
