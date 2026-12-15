import Proofs.QuicStreamResetLocalWindow
import Expected.QuicStreamResetLocalX86Access
import Proofs.QuicStreamResetLocalX86Prepare
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


theorem stack_written {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Mem) (value : Address) :
    (m.writeSize .q p.frame value).readSize .q
      p.frame = value := by
  let a := p.frame
  have endFit : a.toNat + 8 ≤ 2^64 := by
    have h : a.toNat + 16 ≤ 2^64 := geo.writeValid
    omega
  change (m.writeSize .q a value).readSize .q a = value
  apply BitVec.eq_of_toNat_eq
  rw [← Quic.HeapFree.X86_64.le64 _ _ endFit]
  have written (q : Nat) :
      bytes (m.writeSize .q a value) q = (Write.mk a.toNat 8 value.toNat).apply (bytes m) q := by
    have eq := Quic.HeapFree.X86_64.write8_bytes m a.toNat value q endFit
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    unfold bytes
    rw [eq]
    unfold Write.apply
    split
    · rename_i fit
      have digit := Quic.HeapFree.X86_64.toLE_shift 8 value (q-a.toNat) (by omega)
      exact digit.symm
    · rfl
  have eq := StreamDrop.readLE_agree (base := a.toNat) (other := a.toNat) (width := 8)
    (fun i _ => written (a.toNat+i))
  rw [eq, StreamDrop.read_write_eq]
  exact Nat.mod_eq_of_lt value.isLt

structure AtDrop {os : OS} (a : Invocation os) (t : Cpu) : Prop where
  pc : t.rip = a.callee.actualEntry
  link : t.mem.readSize .q t.regs.rsp = continuation a.callee
  sp : t.regs.rsp = (buffers a).frame
  live : t.ms = none
  env : ambient t = ambient a.initial
  regs : ∀ j, preserved j → t.regs.get j = a.initial.regs.get j
  state : t.regs.rdi = (buffers a).state
  offset : t.regs.rsi = (buffers a).offset
  ret : t.mem.readSize .q (buffers a).sp = (buffers a).ret
  memory : MemoryFrame (allowed (buffers a)) a.initial.mem t.mem

def callEvent (p : Buffers) : Event := (⟨addr p.entry 57,5,[(.write,p.frame,8)]⟩ : Event)

theorem invoke (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 57) :
    let p := buffers a
    ∃ t, Steps p.entry [callEvent p] s t ∧ AtDrop a t ∧
      ∀ i < p.extent, current a t i = current a s i := by
  let p := buffers a
  obtain ⟨dest,ret⟩ := e.link.targets e.incoming.1
  let t := scalar p.entry s 57
  have run := scalarStep (s := s) 57 (by decide) (ctl.image e) pc ctl.live (codePC e)
    (fun _ => childPC e) (by intro h; contradiction) (.stop t)
  have sp : s.regs.rsp - 8 = p.frame := by
    rw [ctl.sp]; unfold Buffers.frame p; bv_omega
  have obs : observe p.entry 57 s = callEvent p := by
    change Event.mk _ _ [(.write,s.regs.rsp - 8,8)] = _
    rw [sp]; rfl
  rw [obs] at run
  have mem : t.mem = s.mem.writeSize .q p.frame (addr p.entry 62) := by
    change s.mem.writeSize .q (s.regs.rsp - 8) _ = _
    rw [sp]
  have w : MemoryFrame p.stackWrite.Contains s.mem t.mem := by
    rw [mem]
    have hit := e.geometry.stackMem (d := 0) (by decide)
    rw [show (buffers a).frame + BitVec.ofNat 64 0 = p.frame from BitVec.add_zero _] at hit
    exact StreamDrop.X86_64.MemoryFrame.word _ _ _ hit
  refine ⟨t,run,⟨?_,?_,sp,ctl.live,ctl.env,?_,ctl.state,ctl.offset,?_,
    ctl.memory.trans (w.weaken fun _ hit => Or.inr hit)⟩,?_⟩
  · change p.entry + 96 = _
    rw [dest]; cases os <;> rfl
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [sp,mem,stack_written e.geometry,ret]; cases os <;> rfl
  · intro j hj
    have prior := ctl.regs j hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> exact prior
  · refine (w.read64 _ ?_).trans ctl.ret
    intro i hi hit
    have endLt := hit.2
    change ((buffers a).sp + BitVec.ofNat 64 i).toNat < p.frame.toNat + 16 at endLt
    have non : 16 ≤ p.sp.toNat := e.geometry.nonWrapping
    have frameNat : p.frame.toNat + 16 = p.sp.toNat := by
      rw [Buffers.frame,BitVec.toNat_sub_of_le non]
      change p.sp.toNat - 16 + 16 = _
      omega
    have valid : p.frame.toNat + 24 ≤ 2^64 := by cases os <;> exact e.geometry.stackValid
    change (p.sp + BitVec.ofNat 64 i).toNat < _ at endLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at endLt
    omega
  · exact w.state (p := p.drop os.profile) e.geometry.stateValid
      (fun v st stack => e.geometry.stateApart (p.stackRead os.profile) (by simp [p]) v st
        (writable_readable _ stack))

end Quic.StreamResetLocal.X86_64
