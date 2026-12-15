import Proofs.QuicStreamResetLocalX86Unique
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

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 62, 2, []⟩, ⟨addr p.entry 64, 4, []⟩, ⟨addr p.entry 68, 1, [(.read, p.sp, 8)]⟩]

def returnZero (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b s 62) 64) 68

structure Restored {os : OS} (a : Invocation os) (s : Cpu) : Prop where
  sp : s.regs.rsp = (buffers a).sp - 8
  live : s.ms = none
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  ambient : ambient s = ambient a.initial
  image : readsImage s.mem.read (buffers a).entry x86Image
  returning : s.mem.readSize .q (buffers a).sp = (buffers a).ret

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000 in
theorem return_zero {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} (entry : Loaded l a) (ctl : Restored a s) (pc : s.rip = addr (buffers a).entry 62) :
    let p := buffers a
    let t := returnZero p.entry s
    Steps p.entry (returnTrace p) s t ∧ t.rip = p.ret ∧ t.mem = s.mem ∧
    t.regs.rax = 0 ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧ ambient t = ambient a.initial := by
  let p := buffers a
  let s68 := scalar p.entry s 62
  let s70 := scalar p.entry s68 64
  let s74 := scalar p.entry s70 68
  have image := ctl.image
  have code := codePC entry
  have stack : s70.regs.rsp = p.sp := by
    change s.regs.rsp + 8 = p.sp
    rw [ctl.sp]
    change p.sp - 8 + 8 = p.sp
    bv_omega
  have returning : s70.mem.readSize .q s70.regs.rsp = p.ret := by
    rw [stack]
    exact ctl.returning
  have canonicalRet : canonical (s70.mem.readSize .q s70.regs.rsp) = true := by
    rw [returning,show p.ret = _ from entry.returning]
    exact entry.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s74 := by
    have execution :=
      scalarStep 62 (by decide) image pc ctl.live code
        (fun h => by contradiction) (fun h => by contradiction)
        (scalarStep (s := s68) 64 (by decide) image rfl ctl.live code
          (fun h => by contradiction) (fun h => by contradiction)
          (scalarStep (s := s70) 68 (by decide) image rfl ctl.live code
            (fun h => by contradiction) (fun _ => canonicalRet) (.stop s74)))
    simpa only [observe, returnTrace, stack] using execution
  refine ⟨reached, returning, rfl, rfl, ?_, ctl.live, ?_, ctl.ambient⟩
  · change s70.regs.rsp + 8 = a.initial.regs.rsp + 8
    rw [stack,entry.sp]
  · intro j h
    have same : s74.regs.get j = s.regs.get j := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact same.trans (ctl.regs j h)

end Quic.StreamResetLocal.X86_64
