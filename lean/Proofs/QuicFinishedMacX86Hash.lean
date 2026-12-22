import Proofs.QuicFinishedMacX86Expand

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}

open Quic.ExpandLabel (collect_eq)

def hashLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+110,3,[]⟩,⟨base+113,5,[(.write,spot s 1440-8,8)]⟩]

structure ForHash (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = hashPC base
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = spot s 1432
  dst : t.regs.r13 = s.regs.rsi
  tls : t.regs.rbp = s.regs.rbp
  arg : t.regs.rdi = s.regs.rbp
  ret : t.mem.readSize .q t.regs.rsp = base+118
  fixed : Fixed s t.mem
  headers : Headers s t.mem
  result : Expanded (bottom s) 1824 (pointers base s) (count s) s.mem.read t.mem.read

theorem Derived.start (h : Derived base s t) (e : Entry os base s)
    (can : canonical (hashPC base) = true) :
    ∃ u, Path base t (hashLog base s) u ∧ ForHash base s u := by
  have code := h.fixed.code e
  have pc : t.rip = base+110 := h.pc
  have p := single110 (s:=t) code pc h.live
  have resume : (op110 t).rip = base+113 := by
    change t.rip+3 = _
    rw [pc,BitVec.add_assoc];rfl
  have q := call113 (s:=s) (t:=op110 t) code resume h.live h.sp can
  have d := stored t.mem s e (base+118) (i:=1432) (by decide)
  have fixed := h.fixed.next e d (by decide)
  refine ⟨_,p.trans q,rfl,h.live,h.df,rfl,h.dst,h.tls,h.tls,read_write_word t.mem (spot s 1432) (base+118),
    fixed,h.headers.keep e d (by decide) (by decide) (by decide),?_,fun _ => fixed.same e⟩
  apply Eq.trans _ h.result.key
  exact collect_eq (d.payload e.stack (k:=1496) (by decide) (by decide) (by decide))

theorem ForHash.word (h : ForHash base s t) (e : Entry os base s) (b : i+8 ≤ 8168) :
    t.mem.readSize .q (atByte s.regs.rbp i) = s.mem.readSize .q (atByte s.regs.rbp i) := by
  apply read_word_unchanged
  intro q hq
  apply h.fixed.same e
  change ¬within (bottom s) 1824 (atByte (atByte s.regs.rbp i) q)
  rw [plus]
  exact e.buffers.tls.away (i:=i+q) (by omega)

theorem ForHash.length (h : ForHash base s t) (e : Entry os base s) : Native.countAt t = count s := by
  rw [Native.countAt,h.arg,count,BitVec.add_assoc]
  exact congrArg BitVec.toNat (h.word e (i:=720) (by decide))

theorem ForHash.visible {x y : Cpu} (h : ForHash base s t) (g : ForHash base x y)
    (e : Entry os base s) (f : Entry os base x) (p : Public s x) : Native.Public t y := by
  unfold Native.Public PublicEquivalent
  rw [h.pc,g.pc,h.arg,g.arg,h.length e,g.length f,h.ret,g.ret,h.sp,g.sp]
  simp only [spot,bottom,p.1,p.2.2.2.1,p.2.2.2.2.1,and_self]

theorem ForHash.entry (h : ForHash base s t) (e : Entry os base s) (r : Resources os link base s) :
    Native.Entry link (hashPC base) t := by
  have g := r.hash t h.sp h.arg h.result.frame
  refine ⟨⟨h.pc,h.live,g.imageLoaded,g.targetCanonical,?_,?_,?_,?_,?_,g.transcriptSeparate,
    g.digestSeparate,g.codeSeparate⟩,g.resume,g.callerEnd,?_,g.shaLoaded,g.shaEnd,g.shaCanonical,
    g.shaSeparate,g.mapped⟩
  · rw [h.ret]
    exact e.codeValid 118 (by decide)
  · rw [h.sp,spot,e.stack.index (by decide)]
    omega
  · rw [h.sp]
    exact e.stack.segment (by decide) (by decide)
  · rw [h.sp,spot,e.stack.index (by decide)]
    have := e.stack.aligned
    omega
  · rw [h.arg]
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
  · rw [h.arg]
    exact e.buffers.tls.bound

end Quic.FinishedMac.X86_64
