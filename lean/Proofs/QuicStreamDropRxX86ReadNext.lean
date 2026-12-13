import Proofs.QuicStreamDropRxX86Nested

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load)

def updateRead (b : Address) (s : Cpu) : Cpu := scalar b (scalar b s 36) 40

def updateReadTrace (p : Buffers) (off : Nat) : List Event :=
  [⟨addr p.entry 36, 4, [(.read, workingStack p, 8)]⟩,
    ⟨addr p.entry 40, 4, [(.read, p.state + BitVec.ofNat 64 off, 8)]⟩]

set_option maxHeartbeats 1000000 in
theorem read_next {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 36)
    {off : Nat} (offFit : off + 8 ≤ a.extent) (head : s.regs.rdx = BitVec.ofNat 64 off) :
    let p := buffers a
    let next := readLE (stateBytes (bytes s.mem) p) off 8
    let t := updateRead p.entry s
    Steps p.entry p.heapEntry (updateReadTrace p off) s t ∧
    t.rip = addr p.entry 44 ∧ Control a t ∧ t.mem = s.mem ∧ t.regs.rdi = p.state ∧
    t.regs.rcx = s.regs.rcx ∧ t.regs.rdx = s.regs.rdx ∧ t.regs.rax = BitVec.ofNat 64 next := by
  let p := buffers a
  let s36 := scalar p.entry s 36
  let s40 := scalar p.entry s36 40
  have image := ctl.image entry
  have code := canonical_code entry
  have state : s36.regs.rdi = p.state := by
    change s.mem.readSize .q s.regs.rsp = _
    rw [ctl.sp]
    exact ctl.saved.state
  have nextAddr : s36.regs.rdi + s36.regs.rdx = p.state + BitVec.ofNat 64 off := by
    change s36.regs.rdi + s.regs.rdx = _
    rw [state, head]
  have reached : Steps p.entry p.heapEntry (updateReadTrace p off) s s40 := by
    have execution :=
      scalarStep (callee := p.heapEntry) 36 (by decide) image pc ctl.live code
        (fun h => by contradiction) (fun h => by contradiction)
        (scalarStep (s := s36) 40 (by decide) image rfl ctl.live code
          (fun h => by contradiction) (fun h => by contradiction) (.stop s40))
    simpa only [observe, updateReadTrace, ctl.sp, nextAddr] using execution
  refine ⟨reached, rfl, ?_, rfl, state, rfl, rfl, ?_⟩
  · apply ctl.keep (t := s40) rfl rfl _ rfl rfl
    intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · change s.mem.readSize .q (s36.regs.rdi + s36.regs.rdx) = _
    rw [nextAddr, ← read_arena s.mem entry.geometry.stateValid offFit]
    simp [p]

end Quic.StreamDropRx.X86_64
