import Proofs.QuicOnFinARM64Test
namespace Quic.OnFin.ARM64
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


structure Launch (base : Address) (s t : State) : Prop where
  pc : t.pc = macPC base
  live : t.status = .Running
  sp : t.sp = work s
  tlsPtr : reg t 20 = tls s
  wire : reg t 21 = reg s 0
  hash : reg t 22 = tls s+616
  secret : reg t 0 = reg s 2
  output : reg t 1 = work s
  link : reg t 30 = base+72
  stable : Stable s t.mem
  mem : t.mem = saves s 6
  saved : ∀ j : Fin 4, reg t (BitVec.ofNat 5 (23+j.val)) = s.mem.read64 (offset (tls s+616) (8*j.val))

theorem cacheRead (e : Entry os base s) (hi : i < 4) :
    (saves s 6).read64 (offset (tls s+616) (8*i)) = s.mem.read64 (offset (tls s+616) (8*i)) := by
  apply read64_agrees
  intro j hj
  apply offSaves e
  apply e.off.mpr
  change ¬within (bottom s) 1968 (atByte (atByte (tls s+616) (8*i)) j)
  rw [plus]
  exact e.buffers.tls.apart _ (e.buffers.digest (inside e.buffers.fit (by omega : 8*i+j < 32)))

def front (base : Address) (s : State) := testLog base s.sp ++
  [⟨base+48,4,[]⟩,⟨base+52,4,[(.read,tls s+616,16)]⟩,
   ⟨base+56,4,[(.read,tls s+616+16,16)]⟩,
   ⟨base+60,4,[]⟩,⟨base+64,4,[]⟩,⟨base+68,4,[]⟩]

theorem launch (e : Entry os base s) (ok : Quic.OnFin.length (pointers base s) = 32) :
    ∃ t, Path base s (front base s) t ∧ Launch base s t := by
  have path := test e
  rw [if_pos ok] at path
  let z12 := tested base s 48
  have pc12 : z12.pc = base+48 := rfl
  have code := saveImage e 6 (by decide)
  have stable : Stable s (saves s 6) := ⟨(prefixPath e).keeps,fun _ _ => rfl⟩
  have grant (i : Nat) (hi : i < 4) :=
    stable.keep.readable _ _ (e.digestRead i hi)
  have g1 : (saves s 6).canRead (tls s+616+0+8) 8 = true := by
    rw [BitVec.add_assoc (tls s+616)]
    exact grant 1 (by decide)
  have g3 : (saves s 6).canRead (tls s+616+16+8) 8 = true := by
    rw [BitVec.add_assoc (tls s+616)]
    exact grant 3 (by decide)
  have p12 := one (s:=z12) (k:=12) code (by decide) pc12 e.live dec12
    (op12_eq _ z12)
  let z13 := op12 z12
  have pc13 : z13.pc = base+52 := by
    change z12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=z13) (k:=13) code (by decide) pc13 e.live dec13
    (op13_eq _ z13 (grant 0 (by decide)) g1)
  let z14 := op13 z13
  have pc14 : z14.pc = base+56 := by
    change z13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=z14) (k:=14) code (by decide) pc14 e.live dec14
    (op14_eq _ z14 (grant 2 (by decide)) g3)
  let z15 := op14 z14
  have pc15 : z15.pc = base+60 := by
    change z14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=z15) (k:=15) code (by decide) pc15 e.live dec15
    (op15_eq _ z15)
  let z16 := op15 z15
  have pc16 : z16.pc = base+64 := by
    change z15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=z16) (k:=16) code (by decide) pc16 e.live dec16
    (op16_eq _ z16)
  let z17 := op16 z16
  have pc17 : z17.pc = base+68 := by
    change z16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have p17 := one (s:=z17) (k:=17) code (by decide) pc17 e.live dec17
    (op17_eq _ z17)
  let t := op17 z17
  have sp : z12.sp = work s := testedSP _ _ _
  refine ⟨t,path.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans p17))))),
    ?_,e.live,sp,rfl,rfl,rfl,rfl,sp,?_,stable,rfl,?_⟩
  · change z17.pc+(-11668) = _
    rw [pc17,BitVec.add_assoc,macPC,BitVec.sub_eq_add_neg];rfl
  · change z17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  · intro j
    have h := cacheRead e j.isLt
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · exact h
    · change (saves s 6).read64 (tls s+616+0+8) = _
      rw [BitVec.add_assoc (tls s+616)]
      exact h
    · exact h
    · change (saves s 6).read64 (tls s+616+16+8) = _
      rw [BitVec.add_assoc (tls s+616)]
      exact h

end Quic.OnFin.ARM64
