import Proofs.QuicHpCoreX86Return
import Proofs.QuicHpCoreX86Restore
import Proofs.QuicHpCorePair

namespace Quic.HpCore.X86_64
open X86 Crypto.X86_64 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract (within atByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 520000
variable {os : OS} {base : Val} {s t : Cpu} {m : Mem}

theorem Stable.mask (h : Stable s m) (e : Entry os base s) (v : Val) (i : Nat) (fit : i+8 ≤ 16) :
    Stable s (m.writeSize .q (atByte s.regs.rdx i) v) := by
  intro p hp
  have miss : ¬within s.regs.rdx 16 p := by
    rcases hp with f | f
    · exact f.2
    · intro hit
      apply e.buffers.mask.apart p hit
      rw [within,e.low]
      have := e.stackLower
      omega
  exact (writeN_outside _ _ _ _ 8 (maskAway e.buffers.mask.bound miss i fit)).trans (h _ hp)

def finishLog (base : Val) (s : Cpu) : List Quic.HeapFree.Registered.Event :=
  [⟨base+112,3,[]⟩,⟨base+115,2,[]⟩,⟨base+117,5,[(.read,staging s+96,8)]⟩,
   ⟨base+122,5,[(.read,staging s+104,8)]⟩,⟨base+127,4,[(.write,s.regs.rdx,8)]⟩,
   ⟨base+131,4,[(.write,s.regs.rdx+8,8)]⟩]

theorem copyRead {m n : Mem} {src dst : Val} (i : Fin 16)
    (h : byteView n = copyPair (byteView m) src dst) :
    n.read (atByte dst i.val) = m.read (atByte src i.val) :=
  (congrArg (fun x : Arm64.Memory => x.read8 (atByte dst i.val)) h).trans (copyPair_bytes _ _ _ i)

theorem commit (e : Entry os base s) (h : Returned base s t) :
    ∃ u, Path base t (finishLog base s) u ∧ Back base s u ∧ u.regs.rax = 0 ∧ u.flags.df = false ∧
      ∀ i : Fin 16, u.mem.read (atByte s.regs.rdx i.val) = (expected (pointers s) s.mem.read)[i].toBitVec := by
  have code := h.stable.code e
  have p112 := single112 (s:=t) code h.pc h.live
  let a := op112 t
  have pc115 : a.rip = base+115 := by change t.rip+3 = _;rw [h.pc,BitVec.add_assoc];rfl
  have p115 := single115 (s:=a) code pc115 h.live
  let b := {a with rip := a.rip+2}
  have branch : op115 a = b := by
    have cc : Cc.ne.eval a.flags = false := by
      unfold a op112
      simp only [h.status]
      rfl
    rw [op115,cc];rfl
  rw [branch] at p115
  have pc117 : b.rip = base+117 := by change a.rip+2 = _;rw [pc115,BitVec.add_assoc];rfl
  have p117 := single117 (s:=b) code pc117 h.live
  let c := op117 b
  have pc122 : c.rip = base+122 := by change b.rip+5 = _;rw [pc117,BitVec.add_assoc];rfl
  have p122 := single122 (s:=c) code pc122 h.live
  let d := op122 c
  have pc127 : d.rip = base+127 := by change c.rip+5 = _;rw [pc122,BitVec.add_assoc];rfl
  have p127 := single127 (s:=d) code pc127 h.live
  let f := op127 d
  have pc131 : f.rip = base+131 := by change d.rip+4 = _;rw [pc127,BitVec.add_assoc];rfl
  have stable : Stable s f.mem := by
    change Stable s (t.mem.writeSize .q t.regs.rbp d.regs.r8)
    rw [h.dst]
    simpa [atByte] using h.stable.mask e d.regs.r8 0 (by decide)
  have p131 := single131 (s:=f) (stable.code e) pc131 h.live
  have done : Stable s (op131 f).mem := by
    change Stable s (f.mem.writeSize .q (t.regs.rbp+8) f.regs.rcx)
    rw [h.dst]
    exact stable.mask e _ 8 (by decide)
  rw [show b.regs.rsp = staging s from h.sp] at p117
  rw [show c.regs.rsp = staging s from h.sp] at p122
  rw [show d.regs.rbp = s.regs.rdx from h.dst] at p127
  rw [show f.regs.rbp = s.regs.rdx from h.dst] at p131
  have path := p112.trans (p115.trans (p117.trans (p122.trans (p127.trans p131))))
  refine ⟨op131 f,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact path
  · change f.rip+4 = _;rw [pc131,BitVec.add_assoc];rfl
  · exact h.live
  · exact h.sp
  · exact done
  · exact h.status
  · exact h.df
  · intro i
    have mem : byteView (op131 f).mem = copyPair (byteView t.mem) (staging s+96) s.regs.rdx := by
      change byteView ((t.mem.writeSize .q t.regs.rbp (t.mem.readSize .q (t.regs.rsp+96))).writeSize .q
        (t.regs.rbp+8) (t.mem.readSize .q (t.regs.rsp+104))) = _
      rw [h.sp,h.dst,byteView_write64,byteView_write64,byteView_read64,byteView_read64,copyPair,
        BitVec.add_assoc];rfl
    exact (copyRead i mem).trans (h.output i)

#print axioms commit

end Quic.HpCore.X86_64
