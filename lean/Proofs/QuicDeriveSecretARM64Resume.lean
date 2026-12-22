import Proofs.QuicDeriveSecretARM64Keep
namespace Quic.DeriveSecret.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


open Quic.MessageHash.ARM64 (RunTo runKeeps)
open Quic.TPWrite.ARM64.Access (Retained)
def transcript (s : State) := payload s.mem.read8 (tls s) (count s)
def childFree (s : State) (p : Address) := p.toNat < s.sp.toNat-608 ∨ s.sp.toNat-96 ≤ p.toNat

theorem memPayload (e : Entry base delta s) :
    (digest (child base s).mem (tls s+704+24) (Native.countAt (child base s))).toList =
      hashed (transcript s) := by
  have bound : count s ≤ 7440 := e.hash.layout.count
  have start : tls s+704+24 = offset (tls s) 728 := by rw [BitVec.add_assoc];rfl
  have eq : Quic.TlsHash.ARM64.bytes (child base s).mem (offset (tls s) 728) (count s) =
      Quic.TlsHash.ARM64.bytes s.mem (offset (tls s) 728) (count s) := by
    apply bytes_agree
    intro i hi
    rw [addOffset]
    exact childAway e (tlsFree e (by omega))
  unfold digest
  rw [childCount e,start,eq]
  unfold hashed transcript payload
  simp [Quic.TlsHash.ARM64.bytes,collect,offset]

theorem notDigest (e : Entry base delta s) (h : ¬region (tls s) 616 32 p) :
    p.toNat < (tls s+616).toNat ∨ (tls s+616).toNat+32 ≤ p.toNat := by
  have eq : (tls s+616).toNat = (tls s).toNat+616 := tlsNat e (i:=616) (by decide)
  by_cases x : p.toNat < (tls s+616).toNat
  · exact .inl x
  by_cases y : (tls s+616).toNat+32 ≤ p.toNat
  · exact .inr y
  exfalso
  refine h ⟨p.toNat-((tls s).toNat+616),by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [tlsNat e (by omega)]
  omega

theorem outsideRegion (e : Entry base delta s) (sep : other s p)
    {k n : Nat} (fit : k+n ≤ 8168) : ¬region (tls s) k n p := by
  rintro ⟨i,hi,rfl⟩
  unfold other at sep
  rw [tlsNat e (by omega)] at sep
  omega

theorem frameCell (e : Entry base delta s) (scope : childFree s p) (away : ¬region (tls s) 616 32 p) :
    (∀ j < 96, p ≠ (child base s).sp - 96 + BitVec.ofNat 64 j) ∧
    OutOfWrites ((child base s).writeReg64 .sp ((child base s).sp - 96)) p := by
  have room := e.room
  have sp : ((child base s).sp-96).toNat = s.sp.toNat-192 := by
    change (stack s - 96).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ (stack s).toNat;rw [stackNat e];omega),stackNat e]
    change s.sp.toNat - 96 - 96 = _
    omega
  unfold childFree at scope
  refine ⟨?_,notDigest e away,?_⟩
  · intro j hj eq
    have pos := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at pos
    omega
  · change p.toNat < ((child base s).sp - 96).toNat - 416 ∨ ((child base s).sp - 96).toNat ≤ p.toNat
    omega

structure Resumed (base : Address) (s t : State) : Prop where
  pc : t.pc = base+52
  live : t.status = .Running
  sp : t.sp = stack s
  bp : tls t = tls s
  secret : reg t 21 = reg s 0
  label : reg t 22 = reg s 1
  length : reg t 23 = reg s 2
  dst : reg t 24 = reg s 3
  keep : Retained s.mem t.mem
  source : Matches t.mem.read8 (tls s) 616 (hashed (transcript s))
  frame : ∀ p, childFree s p → ¬region (tls s) 616 32 p → t.mem.cells p = (saves s 6).cells p

theorem resumed (e : Entry base delta s) {pre body post}
    (h : RunTo (hashPC base) delta (child base s) t pre body post) : Resumed base s t := by
  have keep := (prefixPath e).keeps.trans (runKeeps h)
  obtain ⟨v,rfl,_,_,_,_,_,_,_,_,w,_,_,⟨_,rfl⟩,_,pc,sp,live,_,regs,frame,out⟩ := h
  refine ⟨pc,live,sp,regs 1,regs 2,regs 3,regs 4,regs 5,keep,?_,?_⟩
  · intro i hi
    rw [hashLen] at hi
    have eq := out i hi
    change UInt8.ofNat ((_ : Memory).read8 (offset (tls s) 616 + BitVec.ofNat 64 i)).toNat =
      (digest (child base s).mem (tls s+704+24) (Native.countAt (child base s))).toList[i]! at eq
    rw [memPayload e,addOffset] at eq
    rw [← eq]
    simp
  · intro p scope away
    have sep := frameCell e scope away
    exact frame p sep.1 sep.2

#print axioms resumed
end Quic.DeriveSecret.ARM64
