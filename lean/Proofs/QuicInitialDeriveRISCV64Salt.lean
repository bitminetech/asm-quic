import Proofs.QuicInitialDeriveRISCV64Count
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


def saltArgsLog (base : Address) :=
  [quiet base 50,quiet base 52,quiet base 56,quiet base 60]

theorem saltArgs (e : Entry p base s perm) (a50 : At p base s t 50) (h : Held p s t) :
    ∃ u, Path base t (saltArgsLog base) u ∧ Setup p base s u (base+3872) 62 136 20 ∧ u.mem = t.mem := by
  obtain ⟨p50,a52⟩ := a50.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 136 site50
  have h52 := heldSet a52 h (by decide)
  obtain ⟨p52,a56⟩ := a52.upper e site52
  have h56 := heldSet a56 h52 (by decide)
  obtain ⟨p56,a60⟩ := a56.addi e (written a56 (by decide)) (.inr (valid 11 (by decide)))
    11 (valid 11 (by decide)) (-276) site56
  have eq : offset base 52 + 4096 + sign_extend (m:=64) (-276 : BitVec 12) = base+3872 := by
    unfold offset
    rw [BitVec.add_assoc,BitVec.add_assoc];rfl
  rw [eq] at p56 a60
  have h60 := heldSet a60 h56 (by decide)
  obtain ⟨p60,a62⟩ := a60.addi e (zero _) (.inl rfl) 12 (valid 12 (by decide)) 20 site60
  rw [show (0 : Address) + sign_extend (m:=64) (20 : BitVec 12) = 20 from BitVec.zero_add _] at p60 a62
  have h62 := heldSet a62 h60 (by decide)
  exact ⟨_,p50.trans (p52.trans (p56.trans p60)),⟨a62,h62,
    carried a62 (carried a60 (carried a56 (written a52 (by decide)) (by decide)) (by decide)) (by decide),
    carried a62 (written a60 (by decide)) (by decide),written a62 (by decide)⟩,rfl⟩

theorem keepHeader (e : Entry p base s perm) (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 416) (fit : k+24 ≤ 416) (sep : i+n ≤ k ∨ k+24 ≤ i)
    (hd : Header (rd p t) (offset (stack s) k) len) : Header (rd p u) (offset (stack s) k) len := by
  apply hd.keep
  intro q hq
  change rd p u (offset (offset (stack s) k) (8*q)) = rd p t (offset (offset (stack s) k) (8*q))
  rw [offsetPlus]
  exact wordSame e d hi (by omega) (by omega)

theorem rdEq (p : Placement) (h : u.mem = t.mem) : rd p u = rd p t := by
  unfold rd view
  rw [h]

def beforeSalt (base : Address) (s : RAMMachine) :=
  initLog base s ++ (saltArgsLog base ++ (saltCountLog base s ++ saltDispatchLog base))

theorem saltCall (e : Entry p base s perm) (g : CopyResources p base s) :
    ∃ t u, Path base s (beforeSalt base s) t ∧
      Quic.Copy.RISCV64.ObservedReplay t (copyLog base s (base+3872) 136 20) u ∧
      (copyLog base s (base+3872) 136 20).length ≤ 149 ∧
      At p base s u 82 ∧ Held p s u ∧
      Staged (rd p u) (view p u).byteAt (offset (stack s) 112) salt := by
  obtain ⟨a,path,pa,ha,header⟩ := initSalt e
  obtain ⟨b,q,hb,mb⟩ := saltArgs e pa ha
  obtain ⟨c,r,hc,d1⟩ := hb.saltCount e
  obtain ⟨t,z,h,mt⟩ := saltDispatch hc e.poolAligned (by decide) e
  have span : Quic.ExpandLabel.Span (bottom s) 2048 (base+3872) 20 :=
    ⟨Nat.le_trans (Nat.add_le_add_left (by decide : 20 ≤ 60) _) e.buffers.pool.bound,
      fun a hi => e.buffers.pool.apart _ ⟨hi.1,Nat.lt_of_lt_of_le hi.2
        (Nat.add_le_add_left (by decide : 20 ≤ 60) _)⟩⟩
  obtain ⟨u,call,bound,atU,held,d,bytes⟩ := h.run e g (.inl ⟨rfl,rfl,rfl,rfl⟩) span
  rw [← rdEq p mb] at header
  have hd := keepHeader e d1 (by decide) (by decide) (by decide) header
  rw [← rdEq p mt] at hd
  refine ⟨t,u,path.trans (q.trans (r.trans z)),call,bound,atU,held,Staged.fromCopy
    (keepHeader e d (by decide) (by decide) (by decide) hd) ?_ (saltBytes e.literal)⟩
  intro j hj
  rw [← plus _ 24 j,show atByte (offset (stack s) 112) 24 = offset (stack s) 136 from addOffset _ _ _]
  exact bytes j hj

#print axioms saltCall
end Quic.InitialDerive.RISCV64
