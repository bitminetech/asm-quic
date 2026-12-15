import Proofs.QuicStreamAdvanceX86Finish

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 195, 2, []⟩, ⟨addr p.entry 197, 4, []⟩, ⟨addr p.entry 201, 1, [(.read, p.sp, 8)]⟩]

def returnZero (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b s 195) 197) 201

structure Restored {os : OS} (a : Invocation os) (s : Cpu) : Prop where
  sp : s.regs.rsp = workingStack (buffers a)
  live : s.ms = none
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  ambient : ambient s = ambient a.initial
  image : readsImage s.mem.read (buffers a).entry x86Image
  returning : s.mem.readSize .q (buffers a).sp = (buffers a).ret

set_option maxRecDepth 8000
set_option maxHeartbeats 2400000 in
theorem return_zero {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} (entry : Loaded l a) (ctl : Restored a s) (pc : s.rip = addr (buffers a).entry 195) :
    let p := buffers a
    let t := returnZero p.entry s
    Steps p.entry p.heapEntry (returnTrace p) s t ∧ t.rip = p.ret ∧ t.mem = s.mem ∧
    t.regs.rax = 0 ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧ ambient t = ambient a.initial := by
  let p := buffers a
  let s68 := scalar p.entry s 195
  let s70 := scalar p.entry s68 197
  let s74 := scalar p.entry s70 201
  have image := ctl.image
  have code := canonical_code entry
  have stack : s70.regs.rsp = p.sp := by
    change s.regs.rsp + 40 = p.sp
    rw [ctl.sp]
    unfold workingStack frame
    change p.sp - 48 + 8 + 40 = p.sp
    bv_omega
  have returning : s70.mem.readSize .q s70.regs.rsp = p.ret := by
    rw [stack]
    exact ctl.returning
  have canonicalRet : canonical (s70.mem.readSize .q s70.regs.rsp) = true := by
    rw [returning, entry.returning]
    exact entry.canonicalReturn
  have reached : Steps p.entry p.heapEntry (returnTrace p) s s74 := by
    have execution :=
      scalarStep (callee := p.heapEntry) 195 (by decide) image pc ctl.live code
        (fun h => by contradiction) (fun h => by contradiction)
        (scalarStep (s := s68) 197 (by decide) image rfl ctl.live code
          (fun h => by contradiction) (fun h => by contradiction)
          (scalarStep (s := s70) 201 (by decide) image rfl ctl.live code
            (fun h => by contradiction) (fun _ => canonicalRet) (.stop s74)))
    simpa only [observe, returnTrace, stack] using execution
  refine ⟨reached, returning, rfl, rfl, ?_, ctl.live, ?_, ctl.ambient⟩
  · change s70.regs.rsp + 8 = a.initial.regs.rsp + 8
    rw [stack]
    rfl
  · intro j h
    have same : s74.regs.get j = s.regs.get j := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact same.trans (ctl.regs j h)

end Quic.StreamAdvance.X86_64
