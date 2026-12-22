import Proofs.QuicInitialDeriveRISCV64CID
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


def cidArgsLog (base : Address) :=
  [quiet base 144,quiet base 146,quiet base 150]

theorem cidArgs (e : Entry p base s perm) (pos : At p base s t 144) (h : Held p s t) :
    ∃ u, Path base t (cidArgsLog base) u ∧ Setup p base s u (cid s+8) 152 184 (count p s) ∧ u.mem = t.mem := by
  obtain ⟨p144,a146⟩ := pos.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 184 site144
  have h146 := heldSet a146 h (by decide)
  obtain ⟨p146,a150⟩ := a146.addi e h146.cidPtr (.inr (valid 9 (by decide))) 11 (valid 11 (by decide)) 8 site146
  have h150 := heldSet a150 h146 (by decide)
  obtain ⟨p150,a152⟩ := a150.addReg e (zero _) h150.arg (.inl rfl) (.inr (valid 19 (by decide)))
    12 (valid 12 (by decide)) site150
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p150 a152
  exact ⟨_,p144.trans (p146.trans p150),⟨a152,heldSet a152 h150 (by decide),
    carried a152 (carried a150 (written a146 (by decide)) (by decide)) (by decide),
    carried a152 (written a150 (by decide)) (by decide),written a152 (by decide)⟩,rfl⟩

theorem sameView (p : Placement) (h : u.mem = t.mem) : view p u = view p t := by
  unfold view
  rw [h]

variable {z0 : RAMMachine}

def beforeCID (base : Address) (s : RAMMachine) :=
  saltReloadLog base s ++ (cidHeaderLog base s ++ (cidArgsLog base ++ (cidCountLog base s ++ cidDispatchLog base)))

theorem cidCall (e : Entry p base s perm) (g : CopyResources p base s) (atSalt : At p base s z0 82)
    (held0 : Held p s z0)
    (salt0 : Staged (rd p z0) (view p z0).byteAt (offset (stack s) 112) salt) :
    ∃ t u, Path base z0 (beforeCID base s) t ∧
      Quic.Copy.RISCV64.ObservedReplay t (copyLog base s (cid s+8) 184 (count p s)) u ∧
      (copyLog base s (cid s+8) 184 (count p s)).length ≤ 7*count p s+9 ∧
      At p base s u 172 ∧ Held p s u ∧
      Staged (rd p u) (view p u).byteAt (offset (stack s) 112) salt ∧
      Staged (rd p u) (view p u).byteAt (offset (stack s) 160) (input (pointers base s) (count p s) (view p s).byteAt) := by
  obtain ⟨v0,back,av,hv,mv⟩ := saltReload e atSalt held0
  rw [← rdEq p mv,← sameView p mv] at salt0
  obtain ⟨a,path,pa,ha,sa,header⟩ := cidHeader e av hv salt0
  have al : (cid s+8).toNat%8 = 0 := by
    have mod := e.cidAligned
    rw [BitVec.toNat_add]
    change ((cid s).toNat+8)%(2^64)%8 = 0
    omega
  have size := e.length
  obtain ⟨b,q,hb,mb⟩ := cidArgs e pa ha
  obtain ⟨c,r,hc,d1⟩ := hb.cidCount e
  obtain ⟨t,z,h,mt⟩ := cidDispatch hc al (by decide) e
  obtain ⟨u,call,bound,atU,held,d,bytes⟩ := h.run e g (.inr ⟨rfl,rfl,rfl,rfl⟩) (e.buffers.id size)
  rw [← rdEq p mb] at header
  have hd := keepHeader e d1 (by decide) (by decide) (by decide) header
  rw [← rdEq p mt] at hd
  rw [← rdEq p mb,← sameView p mb] at sa
  have sc := saltKept e d1 (by decide) (by decide) sa
  rw [← rdEq p mt,← sameView p mt] at sc
  refine ⟨t,u,back.trans (path.trans (q.trans (r.trans z))),call,bound,atU,held,
    saltKept e d (by decide) (by omega) sc,Staged.fromCopy
    (keepHeader e d (by decide) (by decide) (.inr (by decide)) hd) ?_ (show Quic.ExpandLabel.collect (view p s).byteAt (cid s+8) (count p s) = _ from rfl)⟩
  intro j hj
  rw [← plus _ 24 j,show atByte (offset (stack s) 160) 24 = offset (stack s) 184 from addOffset _ _ _]
  exact bytes j hj

#print axioms cidCall
end Quic.InitialDerive.RISCV64
