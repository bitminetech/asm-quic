import Proofs.QuicFinishedMacARM64Hash

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

structure ForHash (base : Address) (s t : State) : Prop where
  site : t.pc = hashPC base
  live : t.status = .Running
  sp : t.sp = work s
  dst : reg t 22 = reg s 1
  fixed : Local s t.mem
  headers : Headers s t.mem
  result : Expanded (bottom s) 1792 (pointers base s) (count s) s.mem.read8 t.mem.read8
  tlsPtr : reg t 20 = tls s
  arg : t.readReg64 .x0 = tls s
  link : t.readReg64 .lr = base+148

def hashLog (base : Address) : List Event := [⟨base+140,4,[]⟩,⟨base+144,4,[]⟩]

theorem Derived.start (h : Derived base s t) (e : Entry os base s) :
    ∃ u, Path (win os) base t (hashLog base) u ∧ ForHash base s u := by
  have code := h.fixed.code e
  let z35 := t
  have pc35 : z35.pc = base+140 := h.pc
  have p35 := one (s:=z35) (k:=35) code (by decide) pc35 h.live (dec35 (win os))
    (op35_eq _ z35)
  let z36 := op35 z35
  have pc36 : z36.pc = base+144 := by
    change z35.pc+4 = _
    rw [pc35,BitVec.add_assoc];rfl
  have p36 := one (s:=z36) (k:=36) code (by decide) pc36 h.live (dec36 (win os))
    (op36_eq _ z36)
  let z37 := op36 z36
  refine ⟨z37,p35.trans p36,?_,h.live,h.sp,h.dst,h.fixed,h.headers,h.result,h.tlsPtr,h.tlsPtr,?_⟩
  · change z36.pc+(-768) = _
    rw [pc36,hashPC,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
  · change z36.pc+4 = _
    rw [pc36,BitVec.add_assoc];rfl

theorem ForHash.entry (h : ForHash base s t) (g : Supply os base delta s) :
    Native.Entry (hashPC base) delta t :=
  g.hash t h.site h.live h.sp h.arg h.fixed.stable.keep.perm h.fixed.unchanged

theorem ForHash.length (h : ForHash base s t) (e : Entry os base s) : Native.countAt t = count s := by
  rw [Native.countAt,h.arg,count]
  apply congrArg BitVec.toNat
  apply read64_agrees
  intro j hj
  apply h.fixed.unchanged
  apply e.off.mpr
  rw [BitVec.add_assoc (tls s) 704 16]
  change ¬within (bottom s) 1792 (atByte (atByte (tls s) 720) j)
  rw [plus]
  exact e.buffers.tls.away (i:=720+j) (by omega)

theorem ForHash.visible {x y : State} (h : ForHash base s t) (g : ForHash base x y)
    (e : Entry os base s) (f : Entry os base x) (p : Public s x) : Native.Public t y := by
  unfold Native.Public PublicEquivalent
  rw [h.site,g.site,h.arg,g.arg,h.link,g.link,h.length e,g.length f,h.sp,g.sp]
  simp only [work,p.1,p.2.2.2.1,p.2.2.2.2.1,and_self]

theorem Entry.noDigest (e : Entry os base s) (hit : within (bottom s) 1792 a) :
    ¬within (tls s+616) 32 a := by
  intro h
  apply e.buffers.tls.apart a _ hit
  change within (tls s) 8168 a
  have fit : (tls s).toNat+8168 ≤ 2^64 := e.buffers.tls.bound
  have eq : (tls s+616).toNat = (tls s).toNat+616 := by
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
    · rfl
    · change (tls s).toNat+616 < 2^64
      omega
  rw [within,eq] at h
  unfold within;omega

theorem ForHash.away (h : ForHash base s t) (e : Entry os base s) (p : Address)
    (off : ¬within (bottom s) 1408 p) (d : ¬within (tls s+616) 32 p) :
    (∀ j < 96, p ≠ t.sp - 96 + BitVec.ofNat 64 j) ∧
      OutOfWrites (t.writeReg64 .sp (t.sp - 96)) p := by
  have room := e.room
  have lo := e.low
  have pos : (t.sp-96).toNat = s.sp.toNat-480 := by
    rw [h.sp,work,BitVec.sub_sub]
    exact minusNat _ 480 (by omega)
  unfold within at off d
  refine ⟨?_,?_,?_⟩
  · intro j hj eq
    have loc := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add,pos,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at loc
    omega
  · change p.toNat < (t.readReg64 .x0+616).toNat ∨ (t.readReg64 .x0+616).toNat+32 ≤ p.toNat
    rw [h.arg];omega
  · change p.toNat < (t.sp-96).toNat-416 ∨ (t.sp-96).toNat ≤ p.toNat
    omega

end Quic.FinishedMac.ARM64
