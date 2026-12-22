import Proofs.QuicMaybeKeyUpdateX86Rotate

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.NextRxKeys.X86_64 (wordRead writeAwayPart)
open Quic.ExpandLabel.X86_64 (OS)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val} {os : OS} {v x y : Cpu}


open Quic.PhaseStart.X86_64 (stackBase)
open Quic.PTOPeriodUncapped (apart)

def timerLog (base sp : Val) : List Event :=
  [⟨base+84,3,[]⟩,⟨base+87,7,[]⟩,⟨base+94,5,[(.write,sp-16,8)]⟩]

structure Called (base : Val) (s u v : Cpu) : Prop where
  live : v.ms = none
  pc : v.rip = timerPC base
  stack : v.regs.rsp = inner s
  saved : nonvolatile v = nonvolatile s
  forward : v.flags.df = false
  conn : v.regs.rdi = s.regs.rbx
  now : v.regs.rsi = s.regs.r15+208
  link : returnPC v = base+99
  middle : Outside (bottom s) 1864 u.mem.read v.mem.read
  frame : Framed (bottom s) 1864 (pointers base s) s.mem.read v.mem.read

theorem startTimer (e : Entry os base s) (r : Started base s t) (h : Changed base s t u) :
    ∃ v, Path base u (timerLog base s.regs.rsp) v ∧ Called base s u v := by
  have frame := h.frame r e.toStart
  have safe : Safe base s u := fun a f w _ => frame a f w
  have code := safe.image e.toStart
  have p := single84 code h.pc h.live
  let a := op84 u
  let b := op87 a
  have ip : a.rip = base+87 := by change u.rip+3 = _;rw [h.pc,BitVec.add_assoc];rfl
  have q := single87 (s:=a) code ip h.live
  have pc : b.rip = base+94 := by change a.rip+7 = _;rw [ip,BitVec.add_assoc];rfl
  have z := call94 (t:=b) e code h.live pc h.stack
  let out := pushed s b (timerPC base) (base+99)
  have mid : Outside (bottom s) 1864 u.mem.read out.mem.read := e.toStart.push u _
  have reg : u.regs.r15 = s.regs.r15 := congrArg (fun v => v.2.2.2.2.2) h.saved
  exact ⟨out,p.trans (q.trans z),⟨h.live,rfl,rfl,h.saved,h.forward,congrArg Prod.fst h.saved,
    congrArg (fun v : Val => v+208) reg,read_write_word _ _ _,mid,
    fun x f w => (mid x f).trans (frame x f w)⟩⟩

theorem Called.loc (c : Called base s u v) (e : Start base s) :
    (stackBase v).toNat = s.regs.rsp.toNat-64 := by
  have h := e.stackLower
  rw [stackBase,c.stack,inner,BitVec.sub_sub]
  change (s.regs.rsp-64).toNat = _
  rw [BitVec.toNat_sub_of_le (by change 64 ≤ s.regs.rsp.toNat;omega)];rfl

theorem Called.cover (c : Called base s u v) (e : Start base s) :
    Covers (bottom s) 1864 (stackBase v) 56 := by
  intro a ha
  have := e.stackLower
  unfold within at *
  rw [e.low]
  rw [c.loc e] at ha
  omega

theorem Called.valid (c : Called base s u v) (e : Start base s) :
    (stackBase v).toNat+56 ≤ 2^64 := by
  rw [c.loc e]
  have := e.stackLower
  have := e.stackUpper
  omega

theorem Called.entry (c : Called base s u v) (e : Entry os base s) :
    ∃ r w x, Quic.PhaseStart.X86_64.Entry (timerPC base) v r w x := by
  obtain ⟨r,w,x,g⟩ := e.timer v c.stack c.conn c.now c.frame
  have low := e.stackLower
  have high := e.stackUpper
  have align := e.stackAlign
  have sp : v.regs.rsp.toNat = s.regs.rsp.toNat-16 := by rw [c.stack,e.toStart.slot]
  have layout := e.layout
  refine ⟨r,w,x,⟨g.image,g.ptoImage,c.live,c.pc,by omega,by omega,by omega,c.forward,?_,?_,
    g.stackCanonical,g.stackReadable,g.stackWritable,?_,g.clockCanonical,g.clockReadable,
    g.connReadable,g.nextReadable,g.connWritable,g.ptoExtent,g.ptoExecutable,g.ptoCanonical,
    g.codeExtent,g.codeExecutable,g.codeCanonical,?_,?_,?_,g.codeConn,g.codeStack,g.ptoConn,g.ptoStack⟩⟩
  · rw [c.conn];exact ⟨layout.connAlign,layout.connection.bound⟩
  · rw [c.now]
    refine ⟨?_,layout.clockSpan.bound⟩
    rw [layout.locClock]
    have := layout.stateAlign
    omega
  · change canonical (returnPC v) = _
    rw [c.link];exact e.codeValid 99 (by decide)
  · rw [c.conn,c.now]
    intro i hi j hj eq
    have w := inside layout.connection.bound hi
    rw [show atByte s.regs.rbx i = atByte (s.regs.r15+208) j from eq] at w
    exact layout.separate _ w (layout.clockInside (inside layout.clockSpan.bound hj))
  · rw [c.conn]
    intro i hi j hj eq
    have w := inside layout.connection.bound hi
    rw [show atByte s.regs.rbx i = atByte (stackBase v) j from eq] at w
    exact layout.connection.apart _ w (widen (by decide) (c.cover e.toStart _ (inside (c.valid e.toStart) hj)))
  · rw [c.now]
    intro i hi j hj eq
    have w := inside layout.clockSpan.bound hi
    rw [show atByte (s.regs.r15+208) i = atByte (stackBase v) j from eq] at w
    exact layout.clockSpan.apart _ w (widen (by decide) (c.cover e.toStart _ (inside (c.valid e.toStart) hj)))

end Quic.MaybeKeyUpdate.X86_64
