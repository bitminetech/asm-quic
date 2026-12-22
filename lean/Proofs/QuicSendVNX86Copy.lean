import Proofs.QuicSendVNX86At
import Proofs.QuicSendVNSpan
import Proofs.QuicCopyX86Baseline
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

variable {src : Val} {n ret : Nat} {before : View}
abbrev Range (s : Cpu) := Span (data s) (pointers s) (stackFree s) (fun a => canonical a = true)

structure CopyStart (base : Val) (s t : Cpu) (before : View) (src : Val) (k n ret : Nat) : Prop where
  pc : t.rip = copyPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spillAddress s 18
  bp : t.regs.rbp = s.regs.rdi
  event : t.regs.r12 = s.regs.rsi
  size : t.regs.r13 = BitVec.ofNat 64 (packetSize (data s).d (data s).s)
  scratch : t.regs.r14 = s.regs.r14
  node : t.regs.r15 = s.regs.r15
  ready : Ready s t.mem before
  dst : t.regs.rdi = offset (data s).slot k
  srcEq : t.regs.rsi = src
  arg : t.regs.rdx = spillAddress s 13
  amount : t.mem.readSize .q (spillAddress s 13) = BitVec.ofNat 64 n
  retPC : t.mem.readSize .q (spillAddress s 18) = offset base ret
  site : ret < 376
  aligned : (offset (data s).slot k).toNat % 8 = 0 ∧ src.toNat % 8 = 0

theorem slotBusy (e : Entry os base s) (hi : i ≤ 18) (hj : j < 8) :
    ¬stackFree s (spillAddress s i + BitVec.ofNat 64 j) := by
  have := e.stackLower
  unfold stackFree outside
  rw [slotByte e hi hj]
  omega

theorem copyArgs (e : Entry os base s) (h : CopyStart base s t before src k n ret)
    (g : Range s src k n) :
    ∃ entry : Quic.Copy.X86_64.Entry (copyPC base) t, entry.count = n := by
  have lo := e.stackLower
  have align := e.stackAlign
  have bound := g.count
  refine ⟨⟨h.pc,h.live,h.df,?_,n,?_,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro i hi
    exact (h.ready.stable.clearRead e (e.copySeparate i hi).1).trans (e.copyLoaded i hi)
  · rw [h.arg,h.amount]
  · rw [h.srcEq];exact g.source.bound
  · rw [h.dst];exact g.bound
  · rw [h.dst,h.srcEq];exact g.separate
  · rw [h.dst]
    intro p hit i hi same
    subst p
    exact (g.hit hit).2.1 (e.copySeparate i hi).1.2.2
  · rw [h.dst,h.sp]
    intro p hit i hi same
    subst p
    exact slotBusy e (by decide : 18 ≤ 18) hi (g.hit hit).1
  · rw [h.dst,h.arg]
    intro p hit i hi same
    subst p
    exact slotBusy e (by decide : 13 ≤ 18) hi (g.hit hit).1
  · rw [h.sp,slotNat e (by decide)];omega
  · rw [h.dst,h.srcEq,h.arg,slotNat e (by decide)]
    exact ⟨h.aligned.1,h.aligned.2,by omega⟩
  · rw [h.sp,h.retPC];exact e.codeValid _ h.site

def copyLog (base : Val) (s : Cpu) (src : Val) (k n : Nat) :=
  Quic.Copy.X86_64.expectedTrace (copyPC base) (offset (data s).slot k) src
    (spillAddress s 13) (spillAddress s 18) n

theorem copied (e : Entry os base s) (h : CopyStart base s t before src k n ret)
    (g : Range s src k n) :
    ∃ u, Quic.Copy.X86_64.Executes (copyPC base) (copyLog base s src k n) t u ∧
      At base s u ret before ∧
      Quic.Copy.Copied t.mem.read u.mem.read (offset (data s).slot k) src n ∧
      collect u.mem.read (offset (data s).slot k) n = collect s.mem.read src n ∧
      ∀ i ≤ 18, u.mem.readSize .q (spillAddress s i) = t.mem.readSize .q (spillAddress s i) := by
  obtain ⟨entry,eq⟩ := copyArgs e h g
  obtain ⟨u,run,pc,live,regs,same,copy⟩ := Quic.Copy.X86_64.call _ _ entry
  rw [h.dst,h.srcEq,h.arg,h.sp,eq] at run
  rw [h.sp,h.retPC] at pc
  rw [h.dst,h.srcEq,eq] at copy
  refine ⟨u,run,⟨pc,live,(congrArg (fun a => a.1.df) same).trans h.df,?_,?_,?_,?_,?_,?_,?_⟩,
    copy,g.copied copy (fun _ ha => h.ready.stable.clearRead e ha),?_⟩
  · rw [regs]
    change t.regs.rsp+8 = _
    rw [h.sp];unfold spillAddress;bv_omega
  · rw [regs];exact h.bp
  · rw [regs];exact h.event
  · rw [regs];exact h.size
  · rw [regs];exact h.scratch
  · rw [regs];exact h.node
  · refine ⟨?_,g.slot,h.ready.reserved.update g.slot g.start g.stop (fun _ _ sep => copyOutside copy sep)⟩
    intro a ha
    rw [copy _,if_neg,h.ready.stable _ ha]
    intro hit
    exact (g.hit hit).2.2 (h.ready.outside e ha)
  · intro i hi
    apply read_word_unchanged
    intro j hj
    rw [copy _,if_neg]
    exact fun hit => slotBusy e hi hj (g.hit hit).1

#print axioms copied
end Quic.SendVN.X86_64
