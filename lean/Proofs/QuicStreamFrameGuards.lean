import Proofs.QuicStreamFrameEffect
import Proofs.QuicStreamFrameReadWord

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid)

def empty (q : Request) := q.count = 0 ∧ q.fin = false

instance (q : Request) : Decidable (empty q) := by unfold empty; infer_instance

theorem highZero (q : Request) : q.offset.toBitVec >>> 48 = 0 ↔ representable q := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change q.offset.toNat / 2^48 = 0 ↔ q.offset.toNat < 2^48
  omega

theorem bothZero (q : Request) (x y : Address) (fin : x = if q.fin then 1 else 0)
    (count : y.toNat = q.count) : x ||| y = 0 ↔ empty q := by
  have join : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
    constructor
    · intro h
      constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
      all_goals
        have bit := congrArg (fun z : Address => z.getLsbD i) h
        simp at bit ⊢
        first | exact bit.1 | exact bit.2
    · rintro ⟨rfl,rfl⟩;rfl
  have eq : y = 0 ↔ q.count = 0 := by rw [← count,← BitVec.toNat_inj];rfl
  rw [join,eq,fin,empty]
  cases q.fin <;> simp

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}

theorem Geometry.firstArg (g : Geometry p b) : inside b.args b.request 8 := by
  have hit := g.requestRead (d := 0) (by decide)
  simpa using hit

theorem Installed.requestWord (bank : Installed p b m t slots) (g : Geometry p b)
    {prior after : Word}
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v)
    (target : ∀ v : Address, v.toNat+8 ≤ 2^64 → after v = wordView t v)
    {v : Address} (hit : inside b.args v 8) : after v = prior v := by
  have valid := subvalid g.args hit
  rw [source v valid,target v valid]
  exact sameWord g.args hit (fun _ => bank.input g (by simp [Buffers.inputs]))

theorem badOffsetAnswer (m : Bytes) (allowed : admitted b.q = true) (bad : ¬representable b.q) :
    answer b m = .invalid := by simp [answer,outcome,reference,allowed,bad]

theorem emptyAnswer (m : Bytes) (allowed : admitted b.q = true) (fit : representable b.q)
    (skip : empty b.q) : answer b m = .deferred := by
  simp [answer,outcome,reference,allowed,fit,skip.1,skip.2]

end Quic.StreamFrame.Registered
