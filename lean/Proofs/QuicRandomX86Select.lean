import Proofs.QuicRandomX86Hash
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


variable {off n k i j : Nat} {v : Cpu} {m l : Mem} {p x : Val}

def cursor (s : Cpu) (off : Nat) := offset (dst s) off
def slow (s : Cpu) (off : Nat) := decide (((cursor s off ||| digestPtr s) &&& 7) ≠ 0)

theorem fastAlignment (h : slow s off = false) : (cursor s off).toNat % 8 = 0 := by
  simp [slow] at h
  have low : cursor s off &&& 7 = 0 := by
    have eq := congrArg (fun y : Val => cursor s off &&& y) h
    have absorb (a b : Val) : a &&& (a ||| b) = a := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_or]
      cases a.getLsbD i <;> rfl
    simpa [← BitVec.and_assoc,absorb] using eq
  have bits := congrArg BitVec.toNat low
  rw [BitVec.toNat_and] at bits
  change (cursor s off).toNat &&& (2^3-1) = 0 at bits
  rwa [Nat.and_two_pow_sub_one_eq_mod] at bits

theorem choose (f : Flags) (small : n < 2^64) :
    (if Cc.b.eval (Flags.sub .q (BitVec.ofNat 64 n) 32 f) then BitVec.ofNat 64 n else 32) =
      BitVec.ofNat 64 (min 32 n) := by
  have cmp (a b : Val) : Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
    simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  rw [cmp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change (if decide (n < 32) then _ else _) = _
  by_cases h : n < 32
  · simp [h,Nat.min_eq_right (Nat.le_of_lt h)]
  · simp [h,Nat.min_eq_left (by omega : 32 ≤ n)]

structure Selected (base : Val) (s t v : Cpu) (off n pcOff : Nat) : Prop where
  pc : v.rip = offset base pcOff
  live : v.ms = none
  df : v.flags.df = false
  sp : v.regs.rsp = s.regs.rsp-200
  node : v.regs.r15 = s.regs.r15
  count : v.regs.r12 = BitVec.ofNat 64 (n-min 32 n)
  amount : v.regs.rdx = BitVec.ofNat 64 (min 32 n)
  src : v.regs.rsi = digestPtr s
  dest : v.regs.rdi = cursor s off
  data : Advanced s t v.mem
  hash : HasDigest s t v.mem

def selectLog (base : Val) : List Event := [⟨base+144,5,[]⟩,⟨base+149,3,[]⟩,⟨base+152,4,[]⟩,⟨base+156,3,[]⟩,⟨base+159,3,[]⟩,⟨base+162,5,[]⟩,⟨base+167,3,[]⟩,⟨base+170,3,[]⟩,⟨base+173,3,[]⟩]

theorem selectChunk (e : Entry win base s) (start : Head base s off n t) (h : Hashed base s t u) :
    ∃ v, Path base u (selectLog base) v ∧ Selected base s t v off n 176 ∧
      Cc.ne.eval v.flags = slow s off := by
  have code := h.data.stable.code e
  have pc144 := h.pc
  have p144 := single144 (s:=u) code pc144 h.live
  let z149 := op144 u
  have pc149 : z149.rip = base+149 := by change u.rip+5 = _;rw [pc144,BitVec.add_assoc];rfl
  have p149 := single149 (s:=z149) code pc149 h.live
  let z152 := op149 z149
  have pc152 : z152.rip = base+152 := by change z149.rip+3 = _;rw [pc149,BitVec.add_assoc];rfl
  have p152 := single152 (s:=z152) code pc152 h.live
  let z156 := op152 z152
  have pc156 : z156.rip = base+156 := by change z152.rip+4 = _;rw [pc152,BitVec.add_assoc];rfl
  have p156 := single156 (s:=z156) code pc156 h.live
  let z159 := op156 z156
  have pc159 : z159.rip = base+159 := by change z156.rip+3 = _;rw [pc156,BitVec.add_assoc];rfl
  have p159 := single159 (s:=z159) code pc159 h.live
  let z162 := op159 z159
  have pc162 : z162.rip = base+162 := by change z159.rip+3 = _;rw [pc159,BitVec.add_assoc];rfl
  have p162 := single162 (s:=z162) code pc162 h.live
  let z167 := op162 z162
  have pc167 : z167.rip = base+167 := by change z162.rip+5 = _;rw [pc162,BitVec.add_assoc];rfl
  have p167 := single167 (s:=z167) code pc167 h.live
  let z170 := op167 z167
  have pc170 : z170.rip = base+170 := by change z167.rip+3 = _;rw [pc167,BitVec.add_assoc];rfl
  have p170 := single170 (s:=z170) code pc170 h.live
  let z173 := op170 z170
  have pc173 : z173.rip = base+173 := by change z170.rip+3 = _;rw [pc170,BitVec.add_assoc];rfl
  have p173 := single173 (s:=z173) code pc173 h.live
  let z176 := op173 z173
  have pc176 : z176.rip = base+176 := by change z173.rip+3 = _;rw [pc173,BitVec.add_assoc];rfl
  have small : n < 2^64 := by have := start.extent;unfold size at *;omega
  have amount : z156.regs.rdx = BitVec.ofNat 64 (min 32 n) := by
    change (if Cc.b.eval (Flags.sub .q u.regs.r12 32 u.flags) then u.regs.r12 else 32) = _
    rw [h.count,start.count,choose _ small]
  have src : z167.regs.rsi = digestPtr s := by
    change u.regs.rsp+96 = _
    rw [h.sp,digestPtr,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  have dest : z167.regs.rdi = cursor s off := h.cursor.trans start.cursor
  refine ⟨z176,p144.trans (p149.trans (p152.trans (p156.trans (p159.trans (p162.trans (p167.trans (p170.trans (p173)))))))),⟨pc176,h.live,h.df,h.sp,h.node,?_,amount,src,dest,h.data,h.hash⟩,?_⟩
  · change u.regs.r12 - z156.regs.rdx = _
    rw [amount,h.count,start.count]
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (by omega : min 32 n ≤ n))
    rw [BitVec.ofNat_add] at eq
    rw [← eq,BitVec.add_sub_cancel]
  · change Cc.ne.eval (Flags.logic .b ((z167.regs.rdi ||| z167.regs.rsi) &&& 7) z173.undefBit.1 z173.flags) = _
    rw [src,dest]
    simp [slow,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,BitVec.and_assoc]
    apply Bool.eq_iff_iff.mpr;simp

#print axioms selectChunk
end Quic.Random.X86_64
