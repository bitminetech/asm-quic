import Proofs.QuicStreamDropRxX86Head

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 68, 2, []⟩, ⟨addr p.entry 70, 4, []⟩, ⟨addr p.entry 74, 1, [(.read, p.sp, 8)]⟩]

def returnZero (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b s 68) 70) 74

set_option maxHeartbeats 1000000 in
theorem return_zero {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 68) :
    let p := buffers a
    let t := returnZero p.entry s
    Steps p.entry p.heapEntry (returnTrace p) s t ∧ t.rip = p.ret ∧ t.mem = s.mem ∧
    t.regs.rax = 0 ∧ t.regs.rsp = a.initial.regs.rsp + 8 ∧ t.ms = none ∧
    (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧ ambient t = ambient a.initial := by
  let p := buffers a
  let s68 := scalar p.entry s 68
  let s70 := scalar p.entry s68 70
  let s74 := scalar p.entry s70 74
  have image := ctl.image entry
  have code := canonical_code entry
  have stack : s70.regs.rsp = p.sp := by
    change s.regs.rsp + 24 = p.sp
    rw [ctl.sp]
    unfold workingStack frame
    change p.sp - 32 + 8 + 24 = p.sp
    bv_omega
  have returning : s70.mem.readSize .q s70.regs.rsp = p.ret := by
    rw [stack]
    exact ctl.saved.returning
  have canonicalRet : canonical (s70.mem.readSize .q s70.regs.rsp) = true := by
    rw [returning, entry.returning]
    exact entry.canonicalReturn
  have reached : Steps p.entry p.heapEntry (returnTrace p) s s74 := by
    have execution :=
      scalarStep (callee := p.heapEntry) 68 (by decide) image pc ctl.live code
        (fun h => by contradiction) (fun h => by contradiction)
        (scalarStep (s := s68) 70 (by decide) image rfl ctl.live code
          (fun h => by contradiction) (fun h => by contradiction)
          (scalarStep (s := s70) 74 (by decide) image rfl ctl.live code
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

end Quic.StreamDropRx.X86_64
