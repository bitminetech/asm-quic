import Proofs.QuicStateSizeX86Setup

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.CloseTimer.X86_64 (read_write_word)
open Quic.Layout.X86_64 (readWord_at)

theorem slot136 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 136) = s.regs.rbx := by
  refine (separate (pre12 b s).mem (work s) 0 136 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 136 32
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre10 b s).mem (work s) 40 136 192
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre5 b s).mem (work s) 96 136 s.regs.r15
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre4 b s).mem (work s) 104 136 s.regs.r14
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre3 b s).mem (work s) 112 136 s.regs.r13
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre2 b s).mem (work s) 120 136 s.regs.r12
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre1 b s).mem (work s) 128 136 s.regs.rbp
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre0 b s).mem (addr (work s) 136) s.regs.rbx

theorem slot128 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 128) = s.regs.rbp := by
  refine (separate (pre12 b s).mem (work s) 0 128 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 128 32
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre10 b s).mem (work s) 40 128 192
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre5 b s).mem (work s) 96 128 s.regs.r15
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre4 b s).mem (work s) 104 128 s.regs.r14
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre3 b s).mem (work s) 112 128 s.regs.r13
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre2 b s).mem (work s) 120 128 s.regs.r12
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre1 b s).mem (addr (work s) 128) s.regs.rbp

theorem slot120 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 120) = s.regs.r12 := by
  refine (separate (pre12 b s).mem (work s) 0 120 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 120 32
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre10 b s).mem (work s) 40 120 192
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre5 b s).mem (work s) 96 120 s.regs.r15
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre4 b s).mem (work s) 104 120 s.regs.r14
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre3 b s).mem (work s) 112 120 s.regs.r13
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre2 b s).mem (addr (work s) 120) s.regs.r12

theorem slot112 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 112) = s.regs.r13 := by
  refine (separate (pre12 b s).mem (work s) 0 112 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 112 32
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre10 b s).mem (work s) 40 112 192
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre5 b s).mem (work s) 96 112 s.regs.r15
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre4 b s).mem (work s) 104 112 s.regs.r14
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre3 b s).mem (addr (work s) 112) s.regs.r13

theorem slot104 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 104) = s.regs.r14 := by
  refine (separate (pre12 b s).mem (work s) 0 104 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 104 32
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre10 b s).mem (work s) 40 104 192
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre5 b s).mem (work s) 96 104 s.regs.r15
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre4 b s).mem (addr (work s) 104) s.regs.r14

theorem slot96 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 96) = s.regs.r15 := by
  refine (separate (pre12 b s).mem (work s) 0 96 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 96 32
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre10 b s).mem (work s) 40 96 192
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre5 b s).mem (addr (work s) 96) s.regs.r15

theorem slot40 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 40) = 192 := by
  refine (separate (pre12 b s).mem (work s) 0 40 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  refine (separate (pre11 b s).mem (work s) 48 40 32
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre10 b s).mem (addr (work s) 40) 192

theorem slot48 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 48) = 32 := by
  refine (separate (pre12 b s).mem (work s) 0 48 (addr b 47)
    (by decide) (by decide) (by decide)).trans ?_
  exact read_write_word (pre11 b s).mem (addr (work s) 48) 32

theorem slot0 (b : Address) (s : Cpu) :
    (child b s).mem.readSize .q (addr (work s) 0) = (addr b 47) := by
  exact read_write_word (pre12 b s).mem (addr (work s) 0) (addr b 47)


theorem configuration (e : Entry os l a) :
    Quic.Layout.Registered.configOffsets.map
      (Quic.Layout.readWord (byteAt (child l.actualEntry a.cpu) a.cpu.regs.rdi)) =
    Quic.Layout.Registered.configOffsets.map
      (Quic.Layout.readWord (byteAt a.cpu a.cpu.regs.rdi)) := by
  apply List.map_congr_left
  intro i hi
  have lim : ∀ i ∈ Quic.Layout.Registered.configOffsets, i + 8 ≤ 192 := by decide +kernel
  rw [readWord_at,readWord_at]
  apply congrArg BitVec.toNat
  apply (preSafe13 e).read64
  intro j hj hit
  apply frameApart e (r := (buffers l a).input) (by simp) _ (scratchIn hit)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact inside e.geometry.inputValid (by change i+j < 192; have := lim i hi; omega)

theorem childKeyCorrect (e : Entry os l a) :
    Quic.Layout.X86_64.key os a.child (child l.actualEntry a.cpu) =
      childKey os.profile (buffers l a) (byteAt a.cpu a.cpu.regs.rdi) := by
  let s := a.cpu
  let b := l.actualEntry
  let u := child b s
  have cfg : u.regs.rdi = a.cpu.regs.rdi := rfl
  have len : Quic.Layout.readWord (byteAt u u.regs.rsi) 0 = 192 := by
    rw [readWord_at,show u.regs.rsi + BitVec.ofNat 64 0 = u.regs.rsi from BitVec.add_zero _]
    exact congrArg BitVec.toNat (slot40 b s)
  have out : Quic.Layout.readWord (byteAt u u.regs.rsi) 8 = 32 := by
    rw [readWord_at,show u.regs.rsi + BitVec.ofNat 64 8 = addr (work s) 48 by
      change addr (work s) 40 + _ = _
      unfold addr; bv_omega]
    exact congrArg BitVec.toNat (slot48 b s)
  have ret : u.mem.readSize .q u.regs.rsp = addr b 47 := slot0 b s
  have sp : u.regs.rsp = work s := BitVec.add_zero (work s)
  have rd : u.regs.rdx = addr (work s) 40 + 16 := by
    change addr (work s) 56 = _
    unfold addr; bv_omega
  change Quic.Layout.X86_64.key os a.child u = _
  simp only [Quic.Layout.X86_64.key,Quic.Layout.Registered.publicView,len,out,cfg,ret,rd]
  rw [sp]
  rw [if_pos (by decide),configuration e]
  cases os <;> rfl

end Quic.StateSize.X86_64
