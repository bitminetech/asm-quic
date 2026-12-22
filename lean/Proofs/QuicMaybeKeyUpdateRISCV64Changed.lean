import Proofs.QuicMaybeKeyUpdateRISCV64Rotate

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

theorem expandFrame {area allowed : Nat → Prop} (f : AccessFrame s t area)
    (sub : ∀ i, area i → allowed i) : AccessFrame s t allowed :=
  ⟨f.1,fun i hi => f.2 i (fun h => hi (sub i h))⟩

theorem keepSlots (e : Entry p base s perm) (slots : Slots p s t 13)
    (recent : AccessFrame t u (extra p s)) : Slots p s u 13 := by
  intro i hi
  refine Eq.trans ?_ (slots i hi)
  apply mapped_agrees
  intro j hj
  rw [slot,addOffset]
  exact unchanged recent p _ (e.childSep _ (by omega))

theorem Started.low (r : Started p base s t) : Quic.KeyUpdate.RISCV64.bottom t = bottom s := by
  rw [Quic.KeyUpdate.RISCV64.bottom,r.toReady.spEq,stack,BitVec.sub_sub];rfl

theorem Started.ptr (r : Started p base s t) (b : Address) :
    Quic.KeyUpdate.RISCV64.pointers (updatePC b) t = pointers b s := by
  have eq : Quic.KeyUpdate.RISCV64.conn t = conn s := r.toReady.connEq
  unfold Quic.KeyUpdate.RISCV64.pointers Quic.KeyUpdate.RISCV64.tmp Quic.KeyUpdate.RISCV64.stack
  rw [eq,r.toReady.spEq];rfl

theorem Started.area (r : Started p base s t) (idx : Nat)
    (h : Quic.KeyUpdate.RISCV64.writes p t idx) : extra p s idx := by
  rcases h with ⟨j,hj,eq⟩ | ⟨j,hj,eq⟩ | ⟨a,ok,eq⟩
  · refine Or.inl ⟨1824+j,by omega,?_⟩
    have high : Quic.KeyUpdate.RISCV64.stack t = offset (bottom s) 1824 := by
      rw [Quic.KeyUpdate.RISCV64.stack,r.toReady.spEq,stack,BitVec.sub_sub,offset,bottom]
      bv_omega
    rw [high,offset,BitVec.add_assoc,← BitVec.ofNat_add] at eq
    exact eq
  · rw [r.low] at eq
    exact Or.inl ⟨j,by omega,eq⟩
  · refine Or.inr ⟨a,Or.inl ?_,eq⟩
    have eq : Quic.KeyUpdate.RISCV64.conn t = conn s := r.toReady.connEq
    simp only [writable,Quic.KeyUpdate.RISCV64.pointers,eq] at ok
    exact ok

structure Changed (p : Placement) (base : Address) (s t u : RAMMachine) : Prop where
  pos : At p base s u 106
  sp : HasWord u 2 (stack s)
  owner : HasWord u 9 (conn s)
  state : HasWord u 25 (statePtr s)
  slots : Slots p s u 13
  rotated : Quic.KeyUpdate.Post (bottom s) 1984 (pointers base s) (view p t).byteAt (view p u).byteAt

theorem Started.changed (r : Started p base s t) (e : Entry p base s perm) {log}
    (exec : Quic.KeyUpdate.RISCV64.RunTo p (updatePC base) t u perm log) :
    Changed p base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,_,post,frame⟩ := exec
  have recent := expandFrame (accessOfFrame frame) r.area
  have f : AccessFrame s u (writes p s) :=
    accessTrans (expandFrame r.frame (fun _ h => .inl h)) (expandFrame recent (fun _ h => .inr h))
  rw [r.low,r.ptr] at post
  exact ⟨⟨pc.trans (congrArg some r.link),f⟩,sp.trans r.sp,(regs 2 (by decide)).trans r.owner,
    (regs 10 (by decide)).trans r.state,keepSlots e r.slots recent,post⟩

end Quic.MaybeKeyUpdate.RISCV64
