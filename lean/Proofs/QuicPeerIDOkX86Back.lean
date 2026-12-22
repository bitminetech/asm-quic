import Proofs.QuicPeerIDOkX86Setup
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {i j k n : Nat} {m l : Mem} {q : Bool} {v p x : Val}

def idPtr (s : Cpu) := loc s 190

def agrees (s : Cpu) (m : Mem) :=
  collect m.read (idPtr s) (idSize (size s)) = peerID (collect s.mem.read (host s) (size s))

structure Prepared (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+292
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  bp : t.regs.rbp = tls s
  len : t.regs.r13 = BitVec.ofNat 64 (idSize (size s))
  stable : Stable s t.mem
  bytes : agrees s t.mem

theorem idNext (s : Cpu) : idPtr s+1 = loc s 191 := locAdd s 190 1
theorem idBody (s : Cpu) : idPtr s+2 = loc s 192 := locAdd s 190 2

theorem direct (h : Copied base s t true) : agrees s t.mem := by
  have small : size s ≤ 42 := of_decide_eq_true h.mode.symm
  have hdr := h.packed.header
  simp only [Header,if_true] at hdr
  have first : t.mem.read (idPtr s) = 0 := hdr.1
  have data : collect t.mem.read (loc s 192) (size s) = collect s.mem.read (host s) (size s) := h.bytes
  have length : (collect s.mem.read (host s) (size s)).length = size s := by simp [collect]
  have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (size s)).setWidth 8) = UInt8.ofNat (size s) := by
    apply UInt8.toBitVec_inj.mp
    change (BitVec.ofNat 64 (size s)).setWidth 8 = BitVec.ofNat 8 (size s)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  rw [agrees,idSize,if_pos small,prefixed,peerID,length,if_pos small,first,idNext,idBody,hdr.2,data,byte]
  rfl

structure Long (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base+252
  live : t.ms = none
  df : t.flags.df = false
  sp : t.regs.rsp = s.regs.rsp-344
  bp : t.regs.rbp = tls s
  stable : Stable s t.mem
  header : Header s t.mem false
  bytes : collect t.mem.read (loc s 56) (size s) = collect s.mem.read (host s) (size s)

def backShortLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+108,8,[(.read,loc s 240,8)]⟩,⟨base+116,8,[(.read,loc s 248,8)]⟩,
   ⟨base+124,2,[]⟩,⟨base+134,5,[]⟩,⟨base+139,5,[]⟩]

theorem backShort (e : Entry win base s) (h : Copied base s t true) :
    ∃ u, Path base t (backShortLog base s) u ∧ Prepared base s u := by
  have code := h.packed.stable.code e
  have pc : t.rip = base+108 := h.pc
  have p := single108 code pc h.live
  let w := op108 t
  have pw : w.rip = base+116 := by change t.rip+8#64 = _;rw [pc,BitVec.add_assoc];rfl
  have l := single116 (s:=w) code pw h.live
  let y := op116 w
  have py : y.rip = base+124 := by change w.rip+8#64 = _;rw [pw,BitVec.add_assoc];rfl
  let z := op124 y
  have pz : y.rip+2#64+8#64 = base+134 := by rw [py,BitVec.add_assoc,BitVec.add_assoc];rfl
  have r := single124 (s:=y) code py h.live (by rw [pz];exact e.codeValid 134 (by decide))
  rw [h.sp] at p
  rw [show w.regs.rsp = s.regs.rsp-344 from h.sp] at l
  have a := single134 (s:=z) code pz h.live
  let b := op134 z
  have pb : b.rip = base+139 := by change z.rip+5#64 = _;rw [show z.rip = base+134 from pz,BitVec.add_assoc];rfl
  have last : b.rip+5#64+148#64 = base+292 := by rw [pb,BitVec.add_assoc,BitVec.add_assoc];rfl
  have j := single139 (s:=b) code pb h.live (by rw [last];exact e.codeValid 292 (by decide))
  refine ⟨_,p.trans (l.trans (r.trans (a.trans j))),last,h.live,h.df,h.sp,h.bp,?_,h.packed.stable,direct (t:=t) h⟩
  change t.regs.r12 + 2 = _
  rw [idSize,if_pos (of_decide_eq_true h.mode.symm),h.count,BitVec.ofNat_add];rfl

def backLongLog (base : Val) (s : Cpu) : List Event :=
  [⟨base+226,8,[(.read,loc s 240,8)]⟩,⟨base+234,8,[(.read,loc s 248,8)]⟩,
   ⟨base+242,2,[]⟩]

theorem backLong (e : Entry win base s) (h : Copied base s t false) :
    ∃ u, Path base t (backLongLog base s) u ∧ Long base s u := by
  have code := h.packed.stable.code e
  have pc : t.rip = base+226 := h.pc
  have p := single226 code pc h.live
  let w := op226 t
  have pw : w.rip = base+234 := by change t.rip+8#64 = _;rw [pc,BitVec.add_assoc];rfl
  have l := single234 (s:=w) code pw h.live
  let y := op234 w
  have py : y.rip = base+242 := by change w.rip+8#64 = _;rw [pw,BitVec.add_assoc];rfl
  let z := op242 y
  have pz : y.rip+2#64+8#64 = base+252 := by rw [py,BitVec.add_assoc,BitVec.add_assoc];rfl
  have r := single242 (s:=y) code py h.live (by rw [pz];exact e.codeValid 252 (by decide))
  rw [h.sp] at p
  rw [show w.regs.rsp = s.regs.rsp-344 from h.sp] at l
  exact ⟨z,p.trans (l.trans r),pz,h.live,h.df,h.sp,h.bp,h.packed.stable,h.packed.header,h.bytes⟩

end Quic.PeerIDOk.X86_64
