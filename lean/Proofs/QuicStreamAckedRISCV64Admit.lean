import Proofs.QuicStreamAckedAccessList
import Proofs.QuicStreamAckedRISCV64LaunchData
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}

theorem Prepared.writeByte (q : Prepared a s m xs) {i : Nat} (fit : i < 104) :
    canWrite (buffers a) (listPtr a + BitVec.ofNat 64 i) 1 :=
  ⟨Or.inl rfl,Nat.mod_one _,Or.inl (Handoff.listArea q (w := 1) (i := i) fit).2⟩

theorem Inserting.entered (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Entered insertModel (d.load (addSite b)) (insertCall a s) := by
  have bound := bound_calls e d
  have dst := destination bound (addSite b)
  have ret := continuation_eq bound (addSite b)
  refine ⟨?_,h.loans e env q⟩
  let l' := d.load (addSite b)
  change RangesAdd.RISCV64.Admitted l' (insertCall a s)
  have lay : RangesAdd.RISCV64.layout l' (insertCall a s) = addLayout (buffers a) (input a).stream l' := h.layout _
  have size : RangesAdd.Registered.listBytes (RangesAdd.RISCV64.bytes (insertCall a s) s)
      (RangesAdd.RISCV64.layout l' (insertCall a s)) = 104 := by
    rw [lay]; exact Handoff.listSize q _
  have pc : s.regs.get? .PC = some l'.actualEntry := h.pc.trans (congrArg some dst.symm)
  have link : s.regs.get? .x1 = some (continuation l') :=
    Eq.trans (show s.regs.get? .x1 = some (linkPC (buffers a) (addSite b)) from h.link)
      (congrArg some ret.symm)
  refine ⟨h.linked e d q,pc,⟨h.listArg,h.reqArg⟩,link,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (d.load (addSite b)).actualEntry.toNat % 4 = 0
    rw [dst]
    have align := e.codeAligned
    have off : (addSite b).target .linuxRV % 4 = 0 := by cases b <;> decide
    simp only [childEntry,bound.base,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · change Sail.BitVec.access (continuation (d.load (addSite b))) 0 = 0#1
    rw [ret]
    unfold linkPC
    rw [bound.base]
    exact address_aligned e _ (by cases b <;> decide)
  · intro t ok v
    change mappedRead a.physical t v = (mappedBytesView a.physical t v.toNat).toBitVec
    simp [mappedBytesView,v.isLt]
  · change (Region.mk (a.physical (listPtr a)) (RangesAdd.Registered.listBytes
      (RangesAdd.RISCV64.bytes (insertCall a s) s) (RangesAdd.RISCV64.layout l' (insertCall a s)))).Valid
    rw [size]; exact env.listValid
  · change ∀ i < RangesAdd.Registered.listBytes (RangesAdd.RISCV64.bytes (insertCall a s) s)
      (RangesAdd.RISCV64.layout l' (insertCall a s)), _
    rw [size]
    exact fun i hi => congrArg some (env.listLinear i hi)
  · intro v i hi eq
    have fit : i < 104 := Nat.lt_of_lt_of_eq hi size
    change some (a.physical v) = some (a.physical (listPtr a)+BitVec.ofNat 64 i) at eq
    rw [← env.listLinear i fit] at eq
    have inj := e.writeInjective _ v _ (q.writeByte fit) 0 (by decide)
    simp only [BitVec.add_zero] at inj
    exact (inj (Option.some.inj eq.symm)).symm
  · intro i hi
    have fit : i < 104 := Nat.lt_of_lt_of_eq hi size
    change ¬ a.footprint (a.physical (listPtr a)+BitVec.ofNat 64 i).toNat
    rw [← env.listLinear i fit]
    simpa only [BitVec.add_zero] using
      e.writesApart _ _ (q.writeByte fit) 0 (by decide)
  · intro t off ok ho _
    have st := CallFrame.trans h.fixed ok
    exact ⟨(e.live t st).2.1,(e.live t st).2.2,env.fetch b t st off ho⟩
  · intro t i w ok width fit align
    have lim : i+w ≤ 104 := Nat.le_trans fit (Nat.le_of_eq size)
    obtain ⟨eq,room⟩ := Handoff.listArea q lim
    apply h.read e ok
    refine ⟨width.elim (fun a => Or.inl a) (fun a => Or.inr (Or.inr a)),?_,Or.inl room⟩
    have al := Handoff.alignedList q
    change ((buffers a).listPtr (input a).stream + BitVec.ofNat 64 i).toNat % w = 0
    rw [eq]
    rcases width with rfl | rfl <;> omega
  · intro t i ok index
    obtain ⟨eq,room⟩ := e.geometry.argument (i := i) (w := 8) (by omega)
    apply h.read e ok
    refine ⟨Or.inr (Or.inr rfl),?_,Or.inr (Or.inr room)⟩
    change ((buffers a).arg .linuxRV + BitVec.ofNat 64 i).toNat % 8 = 0
    rw [eq]
    have := e.geometry.arg_align e.stackAligned
    omega
  · exact fun t ok => env.listCount _ (CallFrame.trans h.fixed ok)
  · intro t i ok fit al
    exact env.listWords t (CallFrame.trans h.fixed ok) i (Nat.le_trans fit (Nat.le_of_eq size)) al

end Quic.StreamAcked.RISCV64
