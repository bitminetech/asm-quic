import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossRISCV64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireLaunch
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

open Quic.RangesAdd (readWord)

theorem work_read (g : Geometry .linuxRV p) (m : Bytes) {j : Nat}
    (fit : j+8 ≤ 32) :
    readWord m ((p.work .linuxRV).toNat+j) = getWork p m j := by
  have valid : (Region.mk (p.work .linuxRV) 32).Valid := Nat.le_trans g.work_area.2 (retireLoan g).limit
  have eq : p.work .linuxRV + BitVec.ofNat 64 j = workWord p j := by
    rw [work_base];unfold workWord slot
    rw [Nat.add_zero,BitVec.add_assoc,BitVec.ofNat_add]
  have pos : (workWord p j).toNat = (p.work .linuxRV).toNat+j := by
    rw [← eq]
    exact offset_nat valid fit (by decide : 0 < 8)
  rw [← pos]
  rfl

theorem RetireStart.requestBytes (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (d : Children l) :
    let req := RecordGone.Registered.requestBytes (bytes a s) (retireBuffers (buffers a) d)
    RecordGone.request req = ⟨a.input.c,item.offset,false⟩ ∧ RecordGone.readLE req 16 8 = 0 := by
  let p := buffers a
  let req := RecordGone.Registered.requestBytes (bytes a s) (retireBuffers p d)
  have word (j : Nat) (fit : j+8 ≤ 32) :
      RecordGone.readLE req j 8 = (getWork p (bytes a s) j).toNat := by
    rw [← work_read e.geometry _ fit,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro k _
    change (bytes a s) ((p.work .linuxRV).toNat+(j+k)) = (bytes a s) ((p.work .linuxRV).toNat+j+k)
    rw [Nat.add_assoc]
  have c : (BitVec.ofNat 64 a.input.c).toNat = a.input.c := by
    have eq : (conn a).toNat = a.input.c := a.input.conn_nat
    rw [← eq,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have r : (BitVec.ofNat 64 item.offset).toNat = item.offset := by
    have fit := (a.input.slotField valid h.atSlot 0 (by decide) (by decide)).fit
    have size : (buffers a).extent < 2^64 := a.input.size ▸ (readWord (arena a a.initial) 0).isLt
    change item.offset + 0 + 8 ≤ (buffers a).extent at fit
    exact Nat.mod_eq_of_lt (show item.offset < 2^64 by omega)
  change RecordGone.request req = _ ∧ RecordGone.readLE req 16 8 = 0
  rw [RecordGone.request,word 0 (by decide),word 8 (by decide),word 16 (by decide),
    h.words.connection,h.words.packet,h.words.lost,c,r]
  exact ⟨rfl,rfl⟩

theorem RetireStart.make (h : RetireStart a s i item) (e : Loaded l a) (d : Children l)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (lost : retireSlot a.input.x item = true) :
    ∃ b : RecordGone.RISCV64.Invocation, RetireContext a d s b ∧ RecordGone.Registered.Resident b.input := by
  let p := buffers a
  let raw : RecordGone.Registered.Buffers :=
    ⟨(d.load .retire).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,p.extent⟩
  have eq : raw = retireBuffers (buffers a) d := by
    unfold raw retireBuffers
    rw [continuation_eq (bound_calls e d)]
    have state : reg s .x10 = p.state := by
      have eq : s.regs.get? .x10 = some (p.state) := h.stateArg
      unfold reg;rw [eq];rfl
    have arg : reg s .x11 = p.work .linuxRV := by
      have eq : s.regs.get? .x11 = some (p.work .linuxRV) := by rw [work_base];exact h.arg
      unfold reg;rw [eq];rfl
    have sp : reg s .x2 = frame p := by
      have eq : s.regs.get? .x2 = some (frame p) := h.sp
      unfold reg;rw [eq];rfl
    have ret : reg s .x1 = linkPC p .retire := by
      have eq : s.regs.get? .x1 = some (linkPC p .retire) := h.link
      unfold reg;rw [eq];rfl
    rw [state,arg,ret,sp]
    have child : (buffers a).childSP .linuxRV = frame p := BitVec.sub_zero _
    rw [child]
  obtain ⟨req,zero⟩ := h.requestBytes e valid d
  have data : ∃ input : RecordGone.Registered.Input (bytes a s) raw,
      RecordGone.Registered.Resident input := by
    rw [eq]
    exact retire_input a.input valid store _ rfl rfl (bytes a s) h.progress h.atSlot lost req zero
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,d.load .retire,p.extent,a.physical,a.footprint,input⟩,⟨rfl,rfl,eq,rfl,rfl⟩,resident⟩

end Quic.DetectLoss.Machine.RISCV64
