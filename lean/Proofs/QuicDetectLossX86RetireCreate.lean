import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireLaunch
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

open Quic.RangesAdd (readWord)

theorem work_read (g : Geometry os.profile p) (m : Mem) {j : Nat}
    (fit : j+8 ≤ 32) :
    readWord (bytes m) ((p.work os.profile).toNat+j) = getWork p m j := by
  have valid : (Region.mk (p.work os.profile) 32).Valid := Nat.le_trans g.work_area.2 (retireLoan g).limit
  have eq : p.work os.profile + BitVec.ofNat 64 j = workWord p j := by
    rw [work_base];unfold workWord slot
    rw [Nat.add_zero,BitVec.add_assoc,BitVec.ofNat_add]
  have pos : (workWord p j).toNat = (p.work os.profile).toNat+j := by
    rw [← eq]
    exact offset_nat valid fit (by decide : 0 < 8)
  rw [← pos]
  have lim : (workWord p j).toNat+8 ≤ 2^64 := by
    change (p.work os.profile).toNat + 32 ≤ 2^64 at valid
    rw [pos];omega
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat]
  exact Quic.HeapFree.X86_64.le64 m (workWord p j) lim

theorem RetireStart.requestBytes (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (d : Children l) :
    let req := RecordGone.Registered.requestBytes (bytes s.mem) (retireBuffers (buffers a) d)
    RecordGone.request req = ⟨a.input.c,item.offset,false⟩ ∧ RecordGone.readLE req 16 8 = 0 := by
  let p := buffers a
  let req := RecordGone.Registered.requestBytes (bytes s.mem) (retireBuffers p d)
  have word (j : Nat) (fit : j+8 ≤ 32) :
      RecordGone.readLE req j 8 = (getWork p s.mem j).toNat := by
    rw [← work_read e.geometry _ fit,StreamAdvance.wordNat]
    apply StreamDropRx.readLE_agree
    intro k _
    change (bytes s.mem) ((p.work os.profile).toNat+(j+k)) = (bytes s.mem) ((p.work os.profile).toNat+j+k)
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
    ∃ b : RecordGone.X86_64.Invocation os, RetireContext a d s b ∧ RecordGone.Registered.Resident b.input := by
  let p := buffers a
  let raw : RecordGone.Registered.Buffers :=
    ⟨(d.load .retire).actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,p.extent⟩
  have eq : raw = retireBuffers (buffers a) d := by
    unfold raw retireBuffers
    rw [continuation_eq (bound_calls e d)]
    rw [h.stateArg,h.arg,h.link,h.sp,child_sp,work_base]
  obtain ⟨req,zero⟩ := h.requestBytes e valid d
  have data : ∃ input : RecordGone.Registered.Input (bytes s.mem) raw,
      RecordGone.Registered.Resident input := by
    rw [eq]
    exact retire_input a.input valid store _ rfl rfl (bytes s.mem) h.progress h.atSlot lost req zero
  obtain ⟨input,resident⟩ := data
  exact ⟨⟨s,d.load .retire,p.extent,a.readable,a.writable,a.executable,input⟩,⟨rfl,rfl,eq,rfl,rfl,rfl⟩,resident⟩

end Quic.DetectLoss.Machine.X86_64
