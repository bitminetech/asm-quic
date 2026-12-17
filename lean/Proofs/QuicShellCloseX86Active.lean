import Proofs.QuicShellCloseX86Finish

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


structure Active (os : OS) (p : Key) (s : Cpu) (n i k : Nat) (t : Cpu) : Prop
    extends Stable os p s n t where
  ctx : t.regs.r12 = p.ctx
  cursor : t.regs.rbx = p.slot i
  left : t.regs.rbp = BitVec.ofNat 64 k

theorem LoopState.active (h : LoopState os p s n i k t) : Active os p s n i k t :=
  ⟨h.toStable,h.ctx,h.cursor,h.left⟩

def replyOffset (os : OS) (q : Request) :=
  if os = .linux then 38 else resumeOffset q

structure Calling (os : OS) (p : Key) (u t : Cpu) (q : Request) (trap : Option Event) : Prop where
  localPC : t.rip ≠ p.ret
  gate : advance (profile os) p t = some (.native trap q)
  ready : Ready os p t q
  scratch : MemoryFrame (area os p) u.mem t.mem
  regs : t.regs.rbx = u.regs.rbx ∧ t.regs.rbp = u.regs.rbp ∧ t.regs.r12 = u.regs.r12
  fs : t.fsBase = u.fsBase
  gs : t.gsBase = u.gsBase
  csr : t.mxcsr = u.mxcsr

theorem resumeCall {v : Word} {q : Request} {trap : Option Event} {r : Cpu}
    (g : Geometry (profile os) p) (h : Active os p s n i k u)
    (c : Calling os p u t q trap) (rep : Reply os p t v r) :
    Active os p s n i k r ∧ Before os p u.mem r.mem ∧
    r.rip = plus p.entry (replyOffset os q) := by
  have scratch : MemoryFrame (area os p) u.mem r.mem :=
    MemoryFrame.trans c.scratch rep.outside
  have fr : Before os p u.mem r.mem := MemoryFrame.weaken scratch (fun _ hx => hx.2.1)
  have saved := Stored.extend g h.stored (MemoryFrame.weaken scratch (fun _ => Or.inl))
  have broad : Frame os p s.mem r.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ => Or.inl))
  have frame : MemoryFrame (p.changed (profile os) n) s.mem r.mem :=
    MemoryFrame.trans h.frame (MemoryFrame.weaken fr (fun _ hx => .inl (.inl hx)))
  obtain ⟨b,bp,r12,_,_,_,df,fs,gs,csr⟩ := rep.keep
  have atCall := c.ready.2.2.2.1
  refine ⟨⟨⟨frame,broad,saved,rep.live,?_,df,fs.trans (c.fs.trans h.fs),
    gs.trans (c.gs.trans h.gs),?_⟩,r12.trans (c.regs.2.2.trans h.ctx),
    b.trans (c.regs.1.trans h.cursor),bp.trans (c.regs.2.1.trans h.left)⟩,fr,?_⟩
  · rw [rep.sp]
    split
    · rename_i he; rw [if_pos he] at atCall;exact atCall.2.2
    · rename_i he; rw [if_neg he] at atCall
      rw [atCall.1];simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · rw [csr,c.csr,h.csr]
  · rw [rep.pc]
    by_cases he : os = .linux
    · rw [if_pos he] at atCall
      simp [replyOffset,he,atCall.1,plus,BitVec.add_assoc]
    · rw [if_neg he] at atCall
      rw [if_neg he,atCall.1];simpa [replyOffset,he] using atCall.2

theorem callWrite (g : Geometry (profile os) p) (foreign : os ≠ .linux)
    (m : Mem) (v : Word) :
    MemoryFrame (area os p) m (m.writeSize .q (p.frame (profile os)-8) v) := by
  apply MemoryFrame.word
  intro j hj
  have stack : (profile os).stack = 8 := by cases os <;> rfl
  refine ⟨foreign,offset_in g.stackValid (g.callSlot stack) hj,?_⟩
  have low := g.low
  have fn := g.frame_nat
  have sub := sub_fit (p.frame (profile os)) (d := 8) (by omega)
  change (p.frame (profile os) - 8).toNat = _ at sub
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem slotRoom (g : Geometry (profile os) p) (hi : i < 4) :
    inside p.context (p.slot i) 8 :=
  inside_offset g.context (d := 16+40*i) (by change _ ≤ p.extent;have := g.extent;omega) (by decide)

theorem slotNext (p : Key) (i : Nat) : p.slot i+40 = p.slot (i+1) := by
  unfold Key.slot plus
  rw [BitVec.add_assoc,show (40 : Word) = BitVec.ofNat 64 40 from rfl,
    ← BitVec.ofNat_add,show 16+40*i+40 = 16+40*(i+1) by omega]

end Quic.ShellClose.X86_64
