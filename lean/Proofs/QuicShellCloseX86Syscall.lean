import Proofs.QuicShellCloseX86Active

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem prepare_linux {l : Load .linuxX86} (e : Loaded .linux l p s)
    (h : Active .linux p s n i k u)
    (start : u.rip = plus p.entry 28)
    (hi : i < 4) {fd : Word} (input : u.mem.readSize .q (p.slot i) = fd)
    (valid : fd.toNat < 2^31) :
    ∃ t, Segment (engine .linux p) p.ret u
      [cpu .linuxX86 p i 28 3 (.slot .read 0 8),
       cpu .linuxX86 p i 31 5 .none] t ∧
      Calling .linux p u t (.close fd) (some ⟨plus p.entry 36,2,[]⟩) := by
  have g := e.geometry
  have broad := h.broad
  let t1 := op488b3b u
  have pc0 : u.rip = plus p.entry 28 := start
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩ = ⟨plus p.entry 28,3,Operand.data .linuxX86 p i (.slot .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Size.bytes,Regs.get] <;> exact h.cursor
  let t2 := opb803000000 t1
  have pc1 : t1.rip = plus p.entry 31 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ = ⟨plus p.entry 31,5,Operand.data .linuxX86 p i .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have arg : t2.regs.rdi = fd := by
    change u.mem.readSize .q (u.regs.rbx) = _
    rw [h.cursor];exact input
  have pc : t2.rip = plus p.entry 36 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  obtain ⟨hit,fetch⟩ := bodyFetch (t := t2) e broad 36 2 (by decide) (by decide)
    .syscall (by rfl) pc h.live
  have gate := syscallGate (s := t2) h.live pc fetch rfl
  rw [pc,arg] at gate
  refine ⟨t2,?_,?_⟩
  rotate_left
  · exact ⟨(e.gates (.inl hit)).2.2,gate,⟨h.live,h.df,alignedFrame g,⟨pc,rfl,h.sp⟩,
      (fun h => by cases h),arg,valid⟩,MemoryFrame.refl _ _,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e broad 28 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op488b3b_eq u h.live]
  refine congrStep (bodyStep (t := t1) e broad 31 5 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ (by rfl) pc1 h.live ?_) ev1
  rw [opb803000000_eq t1 h.live]
  exact .nil _

end Quic.ShellClose.X86_64
