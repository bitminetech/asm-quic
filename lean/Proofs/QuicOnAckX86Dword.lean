import Proofs.QuicOnAckX86Seek

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

private theorem branch_d (a b : Val) (f : Flags)
    (aLow : Value.trunc .d a = a) (bLow : Value.trunc .d b = b) :
    Cc.ne.eval (Flags.sub .d a b f) = decide (a ≠ b) := by
  change a &&& 4294967295 = a at aLow
  change b &&& 4294967295 = b at bLow
  have bound (x : Val) (hx : x &&& 4294967295#64 = x) : x.toNat < 2^32 := by
    have eq := congrArg BitVec.toNat hx
    change x.toNat &&& (2^32-1) = x.toNat at eq
    rw [Nat.and_two_pow_sub_one_eq_mod] at eq
    have hrem := Nat.mod_lt x.toNat (by decide : 0 < 2^32)
    omega
  have ha := bound a aLow
  have hb := bound b bLow
  have h : ((a-b) &&& 4294967295#64) = 0#64 ↔ a = b := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_sub]
    change ((2^64 - b.toNat + a.toNat) % 2^64) &&& (2^32 - 1) = 0 ↔ a.toNat = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
    omega
  change (!((((a-b) &&& 4294967295#64) &&& 4294967295#64) == 0#64)) = _
  simp only [BitVec.and_assoc, BitVec.and_self, beq_iff_eq, h]
  by_cases he : a = b
  · subst b
    simp
  · have neq : ((a-b) &&& 4294967295#64) ≠ 0#64 := fun e => he (h.mp e)
    have lhsFalse := beq_eq_false_iff_ne.mpr neq
    have rhsTrue : decide (a ≠ b) = true := decide_eq_true he
    rw [lhsFalse, rhsTrue]
    rfl

private theorem lowByte (m : Mem) (v : Address) :
    (m.readSize .d v).setWidth 8 = (m.readSize .q v).setWidth 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Mem.readSize,Mem.readN,Size.bytes,hi]

private theorem maskLow (v : Address) :
    v &&& 12 = (v.setWidth 8).setWidth 64 &&& 12 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases sm : i < 8
  · simp only [BitVec.getLsbD_and,BitVec.getLsbD_setWidth,hi,sm,decide_true,Bool.true_and]
  · have mask (j : Fin 64) : 8 ≤ j.val → (12#64).getLsbD j.val = false := by
      decide +revert +kernel
    have h : (12 : Address).getLsbD i = false := mask ⟨i,hi⟩ (Nat.le_of_not_gt sm)
    simp only [BitVec.getLsbD_and,h,Bool.and_false]

theorem freshTest (mem : Mem) (v : Address) (f : Flags) :
    let w := Value.trunc .d (mem.readSize .d v)
    let x := Value.trunc .d (Value.trunc .d w &&& 12)
    Cc.ne.eval (Flags.sub .d (Value.trunc .d x) 8 f) =
      decide (mem.readSize .q v &&& 12 ≠ 8) := by
  dsimp only [Value.trunc,Size.mask]
  simp only [BitVec.and_assoc]
  change Cc.ne.eval (Flags.sub .d (mem.readSize .d v &&& 12) 8 f) = _
  rw [branch_d _ _ _ (by
    simp only [Value.trunc,Size.mask,BitVec.and_assoc];rfl) rfl,maskLow,lowByte,←maskLow]

end Quic.OnAck.X86_64
