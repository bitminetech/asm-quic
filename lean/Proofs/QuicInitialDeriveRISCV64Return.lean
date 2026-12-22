import Proofs.QuicInitialDeriveRISCV64Gate
import Proofs.QuicInstallKeysRISCV64Bridge
import Proofs.QuicDeriveKeysRISCV64Bridge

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



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


theorem stackPart {z : Address} (eq : z = atByte (bottom s) k)
    (fit : k+n ≤ 2048) (h : owns p z n i) : writes p s i := by
  obtain ⟨j,hj,eqj⟩ := h
  change (p.physical (atByte z j)).toNat = i at eqj
  rw [eq,plus] at eqj
  exact .inl ⟨k+j,by omega,eqj⟩

theorem ForExpand.frameScope (r : ForExpand p base s t side ra done) :
    Quic.ExpandLabel.RISCV64.writes p t i → writes p s i := by
  unfold Quic.ExpandLabel.RISCV64.writes
  rw [r.low,r.args]
  rintro (g|g)
  · exact stackPart rfl (by decide) g
  · change owns p (slot s 30) 32 i at g
    exact stackPart (hiSlot s 30).symm (by decide) g

theorem ForDerive.frameScope (r : ForDerive p base s t side ra done) :
    Quic.DeriveKeys.RISCV64.writes p t i → writes p s i := by
  unfold Quic.DeriveKeys.RISCV64.writes Quic.DeriveKeys.RISCV64.outer Quic.DeriveKeys.RISCV64.extra
    Quic.DeriveKeys.RISCV64.stack
  rw [r.pointer,r.low,r.dest]
  rintro (g|g|⟨j,hj,eq⟩)
  · apply stackPart (k:=1520) _ (by decide) g
    rw [← stackAt];unfold atByte;bv_omega
  · exact .inl (by obtain ⟨j,hj,eq⟩ := g;exact ⟨j,by omega,eq⟩)
  · change (p.physical (atByte (atByte (dst s) side.start) j)).toNat = i at eq
    rw [plus] at eq
    have := sideBound side
    exact .inr ⟨side.start+j,by omega,eq⟩

theorem Issued.preserve (r : Issued p base s t ra done) (e : Entry p base s perm)
    (same : ∀ a, ¬within (bottom s) 1632 a → ¬within (dst s) 96 a →
      ¬within (slot s 30) 32 a → (view p u).byteAt a = (view p t).byteAt a) :
    Slots p s u := by
  intro j hj
  refine Eq.trans ?_ (r.slots j hj)
  apply mapped_agrees
  intro k hk
  let a := atByte (slot s j) k
  have addr : a = atByte (bottom s) (1632 + 8 * j + k) := by rw [← plus,hiSlot]
  have pos : a.toNat = (bottom s).toNat + (1632 + 8 * j + k) := by
    rw [addr,(total e).index (by omega)]
  apply same a
  · unfold within;omega
  · exact fun h => e.buffers.output.apart a h (by unfold within;omega)
  · rw [← hiSlot,within,(total e).index (by decide)];omega

theorem ForExpand.finish (r : ForExpand p base s t side ra done) (e : Entry p base s perm)
    (le : done.length ≤ 96) {log}
    (run : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) t u perm log)
    (init : Native.Initialized u) : Phase p base s u ra done ∧ keyAt p base s u side := by
  obtain ⟨_,_,_,_,_,_,⟨pc,sp,regs,ret,frame,post⟩,_⟩ := run
  rw [r.low,r.args] at post
  have layout := riscvLayout (total e)
  have key : atByte (bottom s) 1840 = slot s 26 := hiSlot s 26
  have tmp : atByte (bottom s) (1840+32) = slot s 30 := hiSlot s 30
  have work := layout.workspace
  have away := layout.early (i:=1840) (by decide) (by decide)
  rw [key,tmp] at work
  rw [key] at away
  obtain ⟨prog,seed,k⟩ := r.progress.expand e.buffers le work layout.nested away r.seed e.literal post
  refine ⟨⟨⟨pc.trans (congrArg some r.returnEq),frame_trans r.frame (frame_weaken frame (fun _ => r.frameScope))⟩,
    sp.trans r.sp,(regs 3 (by decide)).trans r.outPtr,init,r.preserve e ?_,prog,seed⟩,k⟩
  intro a off _ sep
  refine post.2 a ?_ sep
  have short : Quic.HkdfExtract.Stack (bottom s) 1632 :=
    ⟨by have := (total e).fits;omega,(total e).aligned⟩
  exact fun h => off (inStack short (by decide) a h)

theorem ForDerive.finish (r : ForDerive p base s t side ra done) (e : Entry p base s perm)
    (pos : done.length = side.start) {log}
    (run : Quic.DeriveKeys.RISCV64.RunTo p (derivePC base) t u perm log)
    (init : Native.Initialized u) :
    Phase p base s u ra (done ++ keys (input (pointers base s) (count p s) (view p s).byteAt) side) ∧
    u.regs.get? .x10 = some (atByte (dst s) side.start + 48) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  rw [r.low,r.args] at post
  have layout := riscvLayout (total e)
  have key : atByte (bottom s) 1840 = slot s 26 := hiSlot s 26
  have tmp : atByte (bottom s) (1840+32) = slot s 30 := hiSlot s 30
  have work := layout.workspace
  have away := layout.late (i:=1840) (by decide) (by decide)
  rw [key,tmp] at work
  rw [key] at away
  obtain ⟨prog,seed⟩ := r.progress.derive e.buffers pos work (by decide) away r.seed r.key post
  rw [r.dest] at ret
  refine ⟨⟨⟨pc.trans (congrArg some r.returnEq),frame_trans r.frame (frame_weaken frame (fun _ => r.frameScope))⟩,
    sp.trans r.sp,(regs 3 (by decide)).trans r.outPtr,init,r.preserve e ?_,prog,seed⟩,ret⟩
  intro a off sep _
  apply post.frame a off
  rw [Quic.DeriveKeys.length]
  exact fun h => sep (e.buffers.half (k:=side) h)

#print axioms ForExpand.finish
#print axioms ForDerive.finish
end Quic.InitialDerive.RISCV64
