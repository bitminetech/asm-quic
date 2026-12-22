import Proofs.QuicPeerIDOkX86Stage
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

theorem hostNat (e : Entry win base s) : (host s).toNat = (tls s).toNat+320 :=
  offset_nat _ 320 (by have := e.tlsEnd;omega)

theorem hostAlign (e : Entry win base s) : (host s).toNat % 8 = 0 := by
  rw [hostNat e];have := e.tlsAligned;omega

theorem destAlign (e : Entry win base s) (q : Bool) : (dest s q).toNat % 8 = 0 := by
  have lo := e.stackLower
  have al := e.stackAlign
  unfold dest
  rw [locNat e (by cases q <;> decide)]
  cases q <;> simp [destIndex] <;> omega

theorem alignedFlag (x y : Val) (f : Flags) (b : Bool)
    (ax : x.toNat%8 = 0) (ay : y.toNat%8 = 0) :
    Cc.ne.eval (Flags.logic .b ((x ||| y) &&& 7) b f) = false := by
  have low (z : Val) (h : z.toNat%8 = 0) : z &&& 7 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod z.toNat 3).trans h
  have zero : (x ||| y) &&& 7 = 0 := by
    have dis : (x ||| y) &&& 7 = (x &&& 7) ||| (y &&& 7) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases (7 : Val).getLsbD i <;> rfl
    rw [dis,low x ax,low y ay];rfl
  rw [zero];rfl

structure Aligned (base : Val) (s t : Cpu) (q : Bool) : Prop where
  pc : t.rip = base + (if q then 75 else 193)
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  bp : t.regs.rbp = tls s
  count : t.regs.r12 = BitVec.ofNat 64 (size s)
  mode : q = decide (size s ≤ 42)
  stable : Stable s t.mem
  header : Header s t.mem q
  src : t.regs.rsi = host s
  dst : t.regs.rdi = dest s q
  amount : t.regs.rdx = BitVec.ofNat 64 (size s)

def alignLog (base : Val) (q : Bool) : List Event :=
  if q then [⟨base+46,8,[]⟩,⟨base+54,7,[]⟩,⟨base+61,3,[]⟩,⟨base+64,3,[]⟩,⟨base+67,3,[]⟩,⟨base+70,3,[]⟩,⟨base+73,2,[]⟩]
  else [⟨base+167,5,[]⟩,⟨base+172,7,[]⟩,⟨base+179,3,[]⟩,⟨base+182,3,[]⟩,⟨base+185,3,[]⟩,⟨base+188,3,[]⟩,⟨base+191,2,[]⟩]

theorem alignShort (e : Entry win base s) (h : Ready base s t true) :
    ∃ u, Path base t (alignLog base true) u ∧ Aligned base s u true := by
  have code := h.stable.code e
  have pc46 : t.rip = base+46 := h.pc
  have p46 := single46 (s:=t) code pc46 h.live
  let z54 := op46 t
  have pc54 : z54.rip = base+54 := by change t.rip+8 = _;rw [pc46,BitVec.add_assoc];rfl
  have p54 := single54 (s:=z54) code pc54 h.live
  let z61 := op54 z54
  have pc61 : z61.rip = base+61 := by change z54.rip+7 = _;rw [pc54,BitVec.add_assoc];rfl
  have p61 := single61 (s:=z61) code pc61 h.live
  let z64 := op61 z61
  have pc64 : z64.rip = base+64 := by change z61.rip+3 = _;rw [pc61,BitVec.add_assoc];rfl
  have p64 := single64 (s:=z64) code pc64 h.live
  let z67 := op64 z64
  have pc67 : z67.rip = base+67 := by change z64.rip+3 = _;rw [pc64,BitVec.add_assoc];rfl
  have p67 := single67 (s:=z67) code pc67 h.live
  let z70 := op67 z67
  have pc70 : z70.rip = base+70 := by change z67.rip+3 = _;rw [pc67,BitVec.add_assoc];rfl
  have p70 := single70 (s:=z70) code pc70 h.live
  let z73 := op70 z70
  have pc73 : z73.rip = base+73 := by change z70.rip+3 = _;rw [pc70,BitVec.add_assoc];rfl
  have src : z64.regs.rsi = host s := congrArg (· + 320) h.bp
  have dst : z64.regs.rdi = dest s true := congrArg (· + 192) h.sp
  have flag : Cc.ne.eval z73.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((z64.regs.rdi ||| z64.regs.rsi) &&& 7) z70.undefBit.1 z70.flags) = false
    rw [dst,src]
    exact alignedFlag _ _ _ _ (destAlign e true) (hostAlign e)
  have p73 := single73No (s:=z73) code pc73 h.live flag
  let z75 := op73No z73
  have pc75 : z75.rip = base+75 := by change z73.rip+2 = _;rw [pc73,BitVec.add_assoc];rfl
  exact ⟨z75,p46.trans (p54.trans (p61.trans (p64.trans (p67.trans (p70.trans (p73)))))),pc75,h.live,h.df,h.sp,h.bp,h.count,h.mode,h.stable,h.header,src,dst,h.count⟩


theorem alignLong (e : Entry win base s) (h : Ready base s t false) :
    ∃ u, Path base t (alignLog base false) u ∧ Aligned base s u false := by
  have code := h.stable.code e
  have pc167 : t.rip = base+167 := h.pc
  have p167 := single167 (s:=t) code pc167 h.live
  let z172 := op167 t
  have pc172 : z172.rip = base+172 := by change t.rip+5 = _;rw [pc167,BitVec.add_assoc];rfl
  have p172 := single172 (s:=z172) code pc172 h.live
  let z179 := op172 z172
  have pc179 : z179.rip = base+179 := by change z172.rip+7 = _;rw [pc172,BitVec.add_assoc];rfl
  have p179 := single179 (s:=z179) code pc179 h.live
  let z182 := op179 z179
  have pc182 : z182.rip = base+182 := by change z179.rip+3 = _;rw [pc179,BitVec.add_assoc];rfl
  have p182 := single182 (s:=z182) code pc182 h.live
  let z185 := op182 z182
  have pc185 : z185.rip = base+185 := by change z182.rip+3 = _;rw [pc182,BitVec.add_assoc];rfl
  have p185 := single185 (s:=z185) code pc185 h.live
  let z188 := op185 z185
  have pc188 : z188.rip = base+188 := by change z185.rip+3 = _;rw [pc185,BitVec.add_assoc];rfl
  have p188 := single188 (s:=z188) code pc188 h.live
  let z191 := op188 z188
  have pc191 : z191.rip = base+191 := by change z188.rip+3 = _;rw [pc188,BitVec.add_assoc];rfl
  have src : z182.regs.rsi = host s := congrArg (· + 320) h.bp
  have dst : z182.regs.rdi = dest s false := congrArg (· + 56) h.sp
  have flag : Cc.ne.eval z191.flags = false := by
    change Cc.ne.eval (Flags.logic .b ((z182.regs.rdi ||| z182.regs.rsi) &&& 7) z188.undefBit.1 z188.flags) = false
    rw [dst,src]
    exact alignedFlag _ _ _ _ (destAlign e false) (hostAlign e)
  have p191 := single191No (s:=z191) code pc191 h.live flag
  let z193 := op191No z191
  have pc193 : z193.rip = base+193 := by change z191.rip+2 = _;rw [pc191,BitVec.add_assoc];rfl
  exact ⟨z193,p167.trans (p172.trans (p179.trans (p182.trans (p185.trans (p188.trans (p191)))))),pc193,h.live,h.df,h.sp,h.bp,h.count,h.mode,h.stable,h.header,src,dst,h.count⟩

theorem alignPath (e : Entry win base s) (h : Ready base s t q) :
    ∃ u, Path base t (alignLog base q) u ∧ Aligned base s u q := by
  cases q
  · exact alignLong e h
  · exact alignShort e h

end Quic.PeerIDOk.X86_64
