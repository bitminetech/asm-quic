import Proofs.QuicFrameStreamX86Read

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.Vget (tagWidth Word)

open Quic.V3.X86_64 (shifted shiftedMemory shiftedRunning shiftedAmbient shiftFirstReg shiftWidthReg dwordMask)

structure Selected (a : Invocation os) (xs : List Address) (k : Address) (i : Nat) (s : Cpu) : Prop where
  reading : Reading a xs k i s
  first : s.regs.r9 = (octet a i).zeroExtend 64
  width : s.regs.r8 = BitVec.ofNat 64 (widthAt a i)
  available : s.regs.rax = BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 i

def widthLog (p : Buffers) : List Event :=
  [⟨p.entry + 75, 3, []⟩,
   ⟨p.entry + 78, 3, []⟩,
   ⟨p.entry + 81, 6, []⟩,
   ⟨p.entry + 87, 3, []⟩,
   ⟨p.entry + 90, 3, []⟩,
   ⟨p.entry + 93, 3, []⟩]

theorem selectWidth (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p22 : At a s 75)
    (first : s.regs.rcx = (octet a i).zeroExtend 64) :
    ∃ t, Runs a (widthLog (buffers a)) s t ∧ Selected a xs k i t ∧ At a t 96 := by
  have h := q.fixed
  have c := h.base
  let u23 := op4189c9 s
  have r22 := site22 e p22
  have p23 : At a u23 78 := by
    refine ⟨?_,p22.live,p22.frame⟩
    change s.rip + 3 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := opc1e906 u23
  have r23 := site23 e p23
  have p24 : At a u24 81 := by
    refine ⟨?_,p23.live,p23.frame⟩
    change u23.rip + 3 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := op41b801000000 u24
  have r24 := site24 e p24
  have p25 : At a u25 87 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.rip + 6 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op49d3e0 u25
  have r25 := site25 e p25
  have p26 : At a u26 90 := by
    have ram : u26.mem = s.mem := shiftedMemory _ _ _ _ _ _
    have live : u26.ms = none := (shiftedRunning _ _ _ _ _ _).trans c.live
    refine ⟨?_,live,?_⟩
    · change u25.rip + 3 = _
      rw [p25.pc,BitVec.add_assoc]
      rfl
    · unfold Framed
      rw [ram]
      exact c.frame
  let u27 := op4889f0 u26
  have r26 := site26 e p26
  have p27 : At a u27 93 := by
    refine ⟨?_,p26.live,p26.frame⟩
    change u26.rip + 3 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op4c29d0 u27
  have r27 := site27 e p27
  have p28 : At a u28 96 := by
    refine ⟨?_,p27.live,p27.frame⟩
    change u27.rip + 3 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have run := r22.append (r23.append (r24.append (r25.append (r26.append (r27)))))
  simp only [observe,p22.pc,p23.pc,p24.pc,p25.pc,p26.pc,p27.pc,List.cons_append,List.nil_append] at run
  have val : u23.regs.rcx = (octet a i).zeroExtend 64 := first
  have rcx : u25.regs.rcx = ((octet a i).zeroExtend 64 : Address) >>> (6 : Nat) := by
    change u24.regs.rcx = _
    rw [show u24.regs = _ from shiftFirstReg _ _ val]
  have eq : u26.regs = {u25.regs with r8 := BitVec.ofNat 64 (widthAt a i)} :=
    shiftWidthReg u25 (octet a i) rfl rcx
  have mem : u28.mem = s.mem := shiftedMemory u25 .shl .q .r8 (Flags.shiftCount .q ((u25.getReg .b .rcx).setWidth 8)) 3
  have ambient : Quic.HeapFree.X86_64.ambient u28 = Quic.HeapFree.X86_64.ambient a.initial :=
    (shiftedAmbient u25 .shl .q .r8 (Flags.shiftCount .q ((u25.getReg .b .rcx).setWidth 8)) 3).trans c.ambient
  have ep : Epilogue a (original a) u28 := by
    refine ⟨p28.frame,?_,?_,p28.live,ambient,?_,?_,?_⟩
    · rw [mem]; exact c.view
    · rw [mem]; exact c.spill
    · change u26.regs.r14 = _; rw [eq]; exact c.r14
    · change u26.regs.r15 = _; rw [eq]; exact c.r15
    · change u26.regs.rsp = _; rw [eq]; exact c.sp
  refine ⟨u28,run,⟨⟨⟨ep,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩,p28⟩
  · rw [mem]; exact h.words
  · change u26.regs.rbx = _; rw [eq]; exact h.state
  · change u26.regs.rbp = _; rw [eq]; exact h.packet
  · change u26.regs.r12 = _; rw [eq]; exact h.output
  · change u26.regs.r13 = _; rw [eq]; exact h.kind
  · change u26.regs.rsi = _; rw [eq]; exact h.stop
  · change u26.regs.rdi = _; rw [eq]; exact h.src
  · change u26.regs.rdx = _; rw [eq]; exact h.ptr
  · change u26.regs.r11 = _; rw [eq]; exact h.mask
  · change u26.regs.r10 = _; rw [eq]; exact q.cursor
  · change u26.regs.r9 = _
    rw [eq]
    change Value.trunc .d s.regs.rcx = _
    rw [first]
    exact dwordMask _
  · change u26.regs.r8 = _
    rw [eq]
  · change u26.regs.rsi - u26.regs.r10 = _
    rw [eq]
    change s.regs.rsi - s.regs.r10 = _
    rw [h.stop,q.cursor]

end Quic.FrameStream.X86_64
