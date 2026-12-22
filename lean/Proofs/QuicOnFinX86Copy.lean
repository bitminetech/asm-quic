import Proofs.QuicOnFinX86Repair
namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

theorem slotIndex (e : Entry os base s) (hi : i ≤ 1992) :
    (s.regs.rsp - BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - i := by
  have := e.stackLower
  have small : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 i).toNat ≤ s.regs.rsp.toNat;rw [small];omega),small]

theorem wireIndex (e : Entry os base s) (hi : i < 32) :
    (atByte (s.regs.rsp-104) i).toNat = (bottom s).toNat+1888+i := by
  have h : (s.regs.rsp-104).toNat = (bottom s).toNat+1888 := by
    have ha : (s.regs.rsp-104).toNat = s.regs.rsp.toNat-104 := slotIndex e (i:=104) (by decide)
    rw [e.low,ha]
    have := e.stackLower
    omega
  have hx : (s.regs.rsp-104).toNat + 32 ≤ 2^64 := by rw [h];have := e.stack.fits;omega
  rw [indexNat hx hi,h]

theorem byteTrunc (m : Mem) (a : Val) :
    (Value.trunc .b (Value.trunc .b (m.readSize .b a))).setWidth 8 = m.read a := by
  simp [Value.trunc,Size.mask,Mem.readSize,Mem.readN,Size.bytes]
  have h : ∀ x : BitVec 8, x &&& 255#8 = x := fun _ => BitVec.and_allOnes
  rw [h,h]

def stepLog (base sp wire : Val) (i : Nat) : List Event :=
  [⟨base+112,5,[(.read,atByte wire i,1)]⟩,
   ⟨base+117,5,[(.write,atByte (sp-104) i,1)]⟩,
   ⟨base+122,3,[]⟩,⟨base+125,4,[]⟩,⟨base+129,2,[]⟩]

def copyByte (s t : Cpu) (i : Nat) :=
  t.mem.writeSize .b (atByte (s.regs.rsp-104) i)
    (Value.trunc .b (Value.trunc .b (t.mem.readSize .b (atByte s.regs.rdi i))))

theorem copyAway (ne : a ≠ atByte (s.regs.rsp-104) i) :
    (copyByte s t i).read a = t.mem.read a := by
  rw [copyByte,readByteWrite,if_neg ne]

theorem copyStable (e : Entry os base s) (r : Ready base s t i) (hi : i < 32) :
    Stable s (copyByte s t i) := by
  intro a ha
  have ne : a ≠ atByte (s.regs.rsp-104) i := by
    intro eq
    have z := (e.apart ha).2
    rw [within,eq,wireIndex e hi] at z
    omega
  exact (copyAway ne).trans (r.stable _ ha)

theorem copyFrame (e : Entry os base s) (r : Ready base s t i) (hi : i < 32) :
    Outside (bottom s) 2000 s.mem.read (copyByte s t i).read := by
  intro a ha
  have ne : a ≠ atByte (s.regs.rsp-104) i := by
    intro eq
    rw [within,eq,wireIndex e hi] at ha
    omega
  exact (copyAway ne).trans (r.frame _ ha)

theorem copyMac (e : Entry os base s) (r : Ready base s t i) (hi : i < 32) :
    collect (copyByte s t i).read (s.regs.rsp-136) 32 =
      (Quic.FinishedMac.reference (inputs (pointers base s) (count s) s.mem.read)).mac := by
  refine (collect_eq ?_).trans r.mac
  intro j hj
  apply copyAway
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [indexNat e.room.bound hj,e.scratch,wireIndex e hi] at h
  omega

theorem copied (e : Entry os base s) (r : Ready base s t i) (hi : i < 32)
    (ok : length (pointers base s) = 32) (hj : j < i+1) :
    (copyByte s t i).read (atByte (s.regs.rsp-104) j) = s.mem.read (atByte s.regs.rdi j) := by
  by_cases eq : j = i
  · subst j
    rw [copyByte,readByteWrite,if_pos rfl,byteTrunc]
    exact r.frame _ (e.buffers.wire.away (show i < length (pointers base s) by omega))
  · refine (copyAway ?_).trans (r.copied j (by omega))
    intro he
    have h := congrArg BitVec.toNat he
    rw [wireIndex e (by omega : j < 32),wireIndex e hi] at h
    omega

end Quic.OnFin.X86_64
