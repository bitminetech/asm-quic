import Proofs.QuicPeerIDOkARM64Copy
import Proofs.QuicPeerIDOkARM64Hash
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Crypto.ARM64.Imported
open Quic.MessageHash.ARM64 (writable)
open Native (inside)

structure Entered (s t : State) (base delta : Address) : Prop where
  pc : t.pc = shaPC base delta
  live : t.status = .Running
  sp : t.sp = buf s
  lr : t.readReg64 .lr = base+320
  arg : t.readReg64 .x0 = buf s
  dst : t.readReg64 .x1 = digestPtr s
  bp : reg t 20 = tls s
  stable : Stable s t.mem
  headers : t.mem.read64 (buf s) = 152 ∧ t.mem.read64 (buf s+8) = 24 ∧
    t.mem.read64 (buf s+16) = BitVec.ofNat 64 (size s)
  data : collect t.mem.read8 (buf s+24) (size s) = collect s.mem.read8 (host s) (size s)
  tag : t.mem.read8 (loc s 158) = 18 ∧ t.mem.read8 (loc s 159) = 32

theorem Entered.size (h : Entered s t base delta) : (message t).bytes.size = size s := by
  rw [count,h.arg,h.headers.2.2];exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem stackAccess (e : Entry base delta s) (p : Address)
    (lo : s.sp.toNat - 768 ≤ p.toNat) (hi : p.toNat < s.sp.toNat) :
    s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true := by
  have room := e.room
  have low : (s.sp-768).toNat = s.sp.toNat-768 := minusNat s.sp 768 room
  let k := p.toNat - (s.sp.toNat - 768)
  have fit : k + 1 ≤ 768 := by unfold k;omega
  have eq : p = offset (s.sp-768) k := by
    apply BitVec.eq_of_toNat_eq
    rw [offsetNat _ _ (by unfold k;omega)]
    unfold k;omega
  rw [eq]
  exact ⟨e.stackRead k _ fit,e.stackWrite k _ fit⟩

theorem setup (e : Entry base delta s) (h : Entered s t base delta) :
    CallerEntry (shaPC base delta) t (message t) 152 := by
  have room := e.room
  have mod := spMod e
  have sp := bufNat e
  have dg := digestNat e
  have stk : entryStack t = s.sp-768 := by
    change t.sp-416#64 = _
    rw [h.sp,buf,BitVec.sub_sub];rfl
  have low : (entryStack t).toNat = s.sp.toNat - 768 := by
    rw [stk];exact minusNat s.sp 768 room
  have len : (message t).bytes.size ≤ 128 := by rw [h.size];exact e.hostBound
  refine ⟨⟨Nat.le_refl 24,(by decide : 24 % 8 = 0),(by decide : 24 ≤ 152),len⟩,
    (by decide : 152 < 2^64),Nat.le_refl 152,(by decide : 24 ≤ 152),
    Nat.lt_of_le_of_lt len (by decide),?_,?_,?_,?_,?_,?_,?_,e.shaExtent,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,payload t,h.pc,h.live,?_⟩
  · rw [h.arg];omega
  · rw [h.dst];omega
  · rw [h.sp];omega
  · rw [h.sp];omega
  · change (t.readReg64 .x0).toNat + 152 ≤ 2^64
    rw [h.arg];omega
  · change (t.readReg64 .x1).toNat + 32 ≤ 2^64
    rw [h.dst];omega
  · change (entryStack t).toNat + 416 ≤ 2^64
    omega
  · intro p hp
    change inside p (t.readReg64 .x1) 32 ∧ inside p (t.readReg64 .x0) 152 at hp
    rw [h.dst,h.arg] at hp
    unfold inside at hp;omega
  · intro p hp
    change inside p (t.readReg64 .x1) 32 ∧ inside p (entryStack t) 416 at hp
    rw [h.dst] at hp
    unfold inside at hp;omega
  · intro p hp
    have away := e.shaFree _ hp.2
    have hit : inside p (t.readReg64 .x1) 32 := hp.1
    rw [h.dst] at hit
    unfold inside at hit;unfold free at away;omega
  · intro p hp
    change inside p (entryStack t) 416 ∧ inside p (t.readReg64 .x0) 152 at hp
    rw [h.arg] at hp
    unfold inside at hp;omega
  · intro p hp
    have away := e.shaFree _ hp.2
    have hit : inside p (entryStack t) 416 := hp.1
    unfold inside at hit;unfold free at away;omega
  · intro p hp
    change inside p (t.readReg64 .x0) 152 at hp
    rw [h.arg] at hp
    unfold inside at hp
    exact h.stable.keep.readable _ _ (stackAccess e p (by omega) (by omega)).1
  · intro p hp
    change inside p (entryStack t) 416 at hp
    unfold inside at hp
    exact h.stable.keep.readable _ _ (stackAccess e p (by omega) (by omega)).1
  · intro p hp
    change inside p (entryStack t) 416 at hp
    unfold inside at hp
    rw [writable h.stable.keep]
    exact (stackAccess e p (by omega) (by omega)).2
  · intro p hp
    change inside p (t.readReg64 .x1) 32 at hp
    rw [h.dst] at hp
    unfold inside at hp
    rw [writable h.stable.keep]
    exact (stackAccess e p (by omega) (by omega)).2
  · rw [h.arg];exact h.headers.1
  · rw [h.arg];exact h.headers.2.1
  · rw [h.arg,h.size];exact h.headers.2.2
  · apply codeLoaded_of_cells e.shaLoaded
    intro i hi
    rw [program_code_length] at hi
    exact h.stable.clearRead e (e.shaFree _ (caller_region_contains_offset
      (callerImage (shaPC base delta)) e.shaExtent i hi))

#print axioms setup
end Quic.PeerIDOk.ARM64
