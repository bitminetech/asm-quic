import Proofs.QuicTPReadX86Range

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def capLog (k : ReadKind) (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (readOffset k + 5),5,[(.write,arg p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 10),5,[(.write,arg p b 40,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 15),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 18),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 21),5,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 26),3,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 29),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 33),5,[(.write,arg p b 8,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (readOffset k + 38),3,[]⟩]

theorem capScope (k : ReadKind) (e : Loaded l a) :
    Scoped os.profile a.b (capLog k os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (readOffset k + 5))
    (by rw [size os]; cases k <;> decide) (by decide) (singleAccess
      (x := (.write,arg os.profile a.b 32,8))
      (show writes os.profile a.b (arg os.profile a.b 32) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 10))
    (by rw [size os]; cases k <;> decide) (by decide) (singleAccess
      (x := (.write,arg os.profile a.b 40,8))
      (show writes os.profile a.b (arg os.profile a.b 40) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 15))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 18))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 21))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 26))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 29))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 33))
    (by rw [size os]; cases k <;> decide) (by decide) (singleAccess
      (x := (.write,arg os.profile a.b 8,8))
      (show writes os.profile a.b (arg os.profile a.b 8) 8 from g.argWrite (by decide)))) ?_
  refine Scoped.cons (g.observed (d := (readOffset k + 38))
    (by rw [size os]; cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem different (a b : Address) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

theorem unsignedHi (a b : Address) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have h := different a b f
  have k := unsignedCarry a b f
  change (!((Flags.sub .q a b f).zf)) = _ at h
  change (!((Flags.sub .q a b f).cf)) = _ at k
  change ((!((Flags.sub .q a b f).cf)) && (!((Flags.sub .q a b f).zf))) = _
  rw [h,k]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,ne_eq,←BitVec.toNat_inj]
  omega

theorem selected (seg : Segment a.b m cur last wire) (f : Flags) :
    (if Cc.a.eval (Flags.sub .q (last-cur) 8 f) then 8 else last-cur) =
      count wire := by
  rw [seg.count_min,unsignedHi]
  change (if decide (8 < (last-cur).toNat) then 8 else last-cur) = _
  by_cases le : (last-cur).toNat ≤ 8
  · simp only [decide_eq_true_eq,if_pos le,if_neg (Nat.not_lt.mpr le)]
  · simp only [decide_eq_true_eq,if_neg le,if_pos (Nat.lt_of_not_ge le)]

end Quic.TPRead.X86_64
