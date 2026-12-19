import Proofs.QuicTPReadARM64PrepareSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}

def passSite (k : Identity) := cidByteOffset k + 20

def prepLog (k : Identity) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (prepareSite k + 0),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 4),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (prepareSite k + 8),4,[]⟩]

theorem prepScope (k : Identity) (e : Loaded l a) : Scoped os.profile a.b (prepLog k a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := prepareSite k + 0)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 4)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := prepareSite k + 8)
    (by rw [size os];cases k <;> decide) (by decide) noAccess) ?_
  exact Scoped.empty

def prepareLog (k : Identity) (b : Buffers) (_n : Nat) :=
  prepLog k b

theorem prepareCID (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s (prepareSite k) cur wire q) (small : v.length ≤ 20)
    (len : reg s 25 = BitVec.ofNat 64 v.length)
    (finish : reg s 26 = last) :
    ∃ t, Route engine os.profile a.b c ((prepareLog k a.b v.length).map Observation.step) s t ∧
      LoopAt a t (if v.length = 0 then passSite k else cidByteOffset k) cur wire q ∧
      reg t 25 = BitVec.ofNat 64 v.length ∧
      reg t 26 = last ∧
      reg t 0 = a.b.slot os.profile ∧ reg t 9 = 0 := by
  have zero : BitVec.ofNat 64 v.length = 0 ↔ v.length = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.pc
  have r0 := prepOpStep0 k (s := s) e h.frame h.live p0
  let u := prepOp0 s
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (prepareSite k + 4) := by
    change s.pc + 4 = _
    rw [p0];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r1 := prepOpStep1 k (s := u) e h.frame h.live p1
  let w := prepOp1 u
  have p2 : w.pc = a.b.entry + BitVec.ofNat 64 (prepareSite k + 8) := by
    change u.pc + 4 = _
    rw [p1];simp only [BitVec.ofNat_add,BitVec.add_assoc];rfl
  have r2 := prepOpStep2 k (s := w) e h.frame h.live p2
  have path : Path engine os.profile a.b (prepLog k a.b) s (prepOp2 w) := by
    have steps := (r0.append r1).append r2
    cases k <;> exact steps
  have run := Route.block (c := c) path (prepScope k e)
  have slot : s.sp + 96 = a.b.slot os.profile := by rw [h.sp];cases os <;> rfl
  unfold prepOp2 at run
  have value : reg w 25 = BitVec.ofNat 64 v.length := len
  simp only [value,zero] at run
  by_cases empty : v.length = 0
  · rw [if_pos empty] at run ⊢
    have dest : w.pc + 24 = a.b.entry + BitVec.ofNat 64 (passSite k) := by
      rw [p2];cases k <;> simp only [BitVec.add_assoc] <;> rfl
    rw [dest] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,len,finish,slot,rfl⟩
  · rw [if_neg empty] at run ⊢
    have dest : w.pc + 4 = a.b.entry + BitVec.ofNat 64 (cidByteOffset k) := by
      rw [p2];cases k <;> simp only [BitVec.add_assoc] <;> rfl
    rw [dest] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,len,finish,slot,rfl⟩

end Quic.TPRead.ARM64
