import Proofs.QuicFinMessageX86Start
import Expected.QuicFinMessageX86Supply
namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

theorem Launch.low (h : Launch base s t) : Quic.FinishedMac.X86_64.bottom t = bottom s := by
  rw [Quic.FinishedMac.X86_64.bottom,h.sp,BitVec.sub_sub]
  rfl

theorem Launch.args (h : Launch base s t) :
    Quic.FinishedMac.X86_64.pointers (macPC base) t =
    child (pointers base s) (atByte (bottom s) 1496) (atByte (bottom s) 1552) := by
  rw [Quic.FinishedMac.X86_64.pointers,h.tls,h.secret,h.output,h.low]
  rfl

theorem Launch.word (h : Launch base s t) (e : Entry os base s) (hi : i+8 ≤ 8168) :
    t.mem.readSize .q (atByte s.regs.rbp i) = s.mem.readSize .q (atByte s.regs.rbp i) := by
  apply read_word_unchanged
  intro j hj
  change t.mem.read (atByte (atByte s.regs.rbp i) j) = s.mem.read (atByte (atByte s.regs.rbp i) j)
  rw [plus]
  apply h.data.frame _ (e.buffers.tls.away (by omega : i+j < 8168))
  intro hx
  exact e.buffers.separate _ ⟨hx.1,by have := hx.2;omega⟩ (inside e.buffers.tls.bound (by omega))

theorem Launch.length (h : Launch base s t) (e : Entry os base s) :
    Quic.FinishedMac.X86_64.count t = count s := by
  rw [Quic.FinishedMac.X86_64.count,h.tls,count,BitVec.add_assoc]
  exact congrArg BitVec.toNat (h.word e (i:=720) (by decide))

theorem Launch.visible {x y : Cpu} (h : Launch base s t) (g : Launch base x y)
    (e : Entry os base s) (f : Entry os base x) (p : Public s x) :
    Quic.FinishedMac.X86_64.Public t y := by
  rw [Quic.FinishedMac.X86_64.Public,h.length e,g.length f,Quic.FinishedMac.X86_64.returnPC,
    Quic.FinishedMac.X86_64.returnPC,h.link,g.link]
  simp only [h.sp,g.sp,h.secret,g.secret,h.output,g.output,h.tls,g.tls,
    p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,and_self]

theorem Launch.entry (h : Launch base s t) (e : Entry os base s) (r : Supply os link base s) :
    Quic.FinishedMac.X86_64.Entry os (macPC base) t ∧
    Quic.FinishedMac.X86_64.Supply os link (macPC base) t := by
  have lower := e.stackLower
  have upper := e.stackUpper
  have sp : t.regs.rsp.toNat = s.regs.rsp.toNat-96 := by
    rw [h.sp,BitVec.toNat_sub_of_le (show (96 : Val).toNat ≤ s.regs.rsp.toNat by change 96 ≤ _;omega)]
    rfl
  have off : ∀ a, stackFree s a → Quic.FinishedMac.X86_64.stackFree t a := by
    unfold stackFree Quic.FinishedMac.X86_64.stackFree outside
    rw [sp]
    intros
    omega
  refine ⟨⟨h.pc,h.live,h.forward,r.codeEnd,?_,?_,r.codeValid,?_,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩,
    r.resources t h.sp h.tls h.secret h.output h.data⟩
  · intro i hi
    have length : (Quic.FinishedMac.Registered.x86Image (win os)).length = 261 :=
      by cases os <;> decide +kernel
    have ha := r.codeSeparate i (by rwa [length] at hi)
    exact (h.data.frame _ (e.off.mp ha.1) (fun w => ha.2.2 ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left (by decide : 4 ≤ 36) _)⟩)).trans (r.code i hi)
  · intro i hi
    obtain ⟨a,b,c⟩ := r.codeSeparate i hi
    rw [Quic.FinishedMac.X86_64.free,h.output,h.tls]
    exact ⟨off _ a,b,fun w => c (e.buffers.member w)⟩
  · rw [Quic.FinishedMac.X86_64.returnPC,h.link]
    exact e.codeValid 53 (by decide)
  · rw [h.low]
    exact ⟨by have := e.stack.fits;omega,e.stack.aligned⟩
  · exact fun a w => e.stackValid a (fun k => w (off _ k))
  · rw [h.low,h.args]
    apply e.buffers.narrow (by decide)
    all_goals
      intro a ha
      rw [within,e.stack.index (by decide)] at ha
      unfold within
      omega
  · refine (Quic.ExpandLabel.collect_eq ?_).trans e.literal
    intro i hi
    apply h.data.frame _ (e.buffers.literal.away hi)
    intro ha
    exact e.buffers.label _ ⟨ha.1,by have := ha.2;omega⟩ (inside e.buffers.literal.bound hi)
  · rw [h.tls]
    exact e.aligned
  · rw [h.tls]
    have w0 : t.mem.readSize .q (s.regs.rbp+704) = s.mem.readSize .q (s.regs.rbp+704) :=
      h.word e (i:=704) (by decide)
    have w1 : t.mem.readSize .q (s.regs.rbp+704+8) = s.mem.readSize .q (s.regs.rbp+704+8) := by
      rw [BitVec.add_assoc]
      exact h.word e (i:=712) (by decide)
    have w2 : t.mem.readSize .q (s.regs.rbp+704+16) = s.mem.readSize .q (s.regs.rbp+704+16) := by
      rw [BitVec.add_assoc]
      exact h.word e (i:=720) (by decide)
    rw [tlsLayout,w0,w1,w2]
    exact e.layout
  · rw [h.length e]
    exact e.length

#print axioms Launch.entry

end Quic.FinMessage.X86_64
