import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Dispatch
namespace Quic.InitialInstall.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



open Quic.InstallKeys (Direction)
open Quic.InstallKeys.ARM64 (wordRead)
variable {d : Direction} {done : List UInt8}


structure Selected (base : Address) (s t : State) (done : List UInt8) (d : Direction) (off : Nat) : Prop
    extends Held base s t done where
  pc : t.pc = base + BitVec.ofNat 64 off
  src : reg t 1 = source base s d
  dest : reg t 0 = target base s d
  amount : reg t 2 = 48

theorem Held.aligned (h : Held base s t done) (e : Entry os base s) : t.spAligned = true := by
  apply Quic.InitialInstall.ARM64.aligned
  rw [h.sp,spot]
  exact e.stack.mod16 (by decide)

def rxStageLog (base : Address) (s : State) : List Event :=
  [⟨base+76,4,[(.write,spot s 2096,8)]⟩,⟨base+80,4,[]⟩,⟨base+84,4,[(.write,spot s 2104,8)]⟩]

theorem Selected.rxStage (h : Selected base s t done d 76) (e : Entry os base s)
    (len : done.length ≤ 96) :
    ∃ u, Path (win os) base t (rxStageLog base s) u ∧ Armed base s u done d 88 := by
  have a : t.sp+192 = spot s 2096 := by rw [h.sp];exact plus _ 1904 192
  have b : t.sp+200 = spot s 2104 := by rw [h.sp];exact plus _ 1904 200
  have perm : t.mem.canWrite (t.sp+192) 8 = true := by
    rw [a,Quic.MessageHash.ARM64.writable h.stable.keep]
    exact e.stackWrite 2096 8 (by decide)
  have p19 := one (s:=t) (k:=19) (h.stable.code e) (by decide) h.pc h.live (dec19 (win os))
    (op19_eq _ _ (h.toHeld.aligned e) perm)
  let z20 := op19 t
  have c20 : z20.pc = base+80 := by
    change t.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have d1 : Changed s 2096 8 t.mem z20.mem := by
    unfold z20 op19
    simp only [a]
    exact stored e _ _ (by decide)
  obtain ⟨r1,g1⟩ := scratch e h.toHeld len d1 (by decide) (by decide)
  have p20 := one (s:=z20) (k:=20) (r1.code e) (by decide) c20 h.live (dec20 (win os)) (op20_eq _ _)
  let z21 := op20 z20
  have h1 : Held base s z21 done := ⟨g1,h.live,r1,h.sp,h.conn,h.space,h.client,h.server⟩
  have c21 : z21.pc = base+84 := by
    change z20.pc+4 = _
    rw [c20,BitVec.add_assoc];rfl
  have b' : z21.sp+200 = spot s 2104 := b
  have perm2 : z21.mem.canWrite (z21.sp+200) 8 = true := by
    rw [b',Quic.MessageHash.ARM64.writable h1.stable.keep]
    exact e.stackWrite 2104 8 (by decide)
  have p21 := one (s:=z21) (k:=21) (r1.code e) (by decide) c21 h.live (dec21 (win os))
    (op21_eq _ _ (h1.aligned e) perm2)
  let z22 := op21 z21
  have d2 : Changed s 2104 8 z21.mem z22.mem := by
    unfold z22 op21
    simp only [b']
    exact stored e _ _ (by decide)
  obtain ⟨r2,g2⟩ := scratch e h1 len d2 (by decide) (by decide)
  have c22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [c21,BitVec.add_assoc];rfl
  change Path _ _ t [⟨base+76,4,[(.write,t.sp+192,8)]⟩] z20 at p19
  change Path _ _ z21 [⟨base+84,4,[(.write,z21.sp+200,8)]⟩] z22 at p21
  rw [a] at p19
  rw [b'] at p21
  refine ⟨z22,p19.trans (p20.trans p21),⟨g2,h.live,r2,h.sp,h.conn,h.space,h.client,h.server⟩,
    c22,h.src,h.dest,?_⟩
  rw [wordKept e d2 (by decide) (by decide) (by decide)]
  change (t.mem.write64 (t.sp+192) (reg t 2)).read64 (spot s 2096) = _
  rw [a,word_roundtrip,h.amount]

def txStageLog (base : Address) (s : State) : List Event :=
  [⟨base+184,4,[(.write,spot s 2096,8)]⟩,⟨base+188,4,[]⟩,⟨base+192,4,[(.write,spot s 2104,8)]⟩]

theorem Selected.txStage (h : Selected base s t done d 184) (e : Entry os base s)
    (len : done.length ≤ 96) :
    ∃ u, Path (win os) base t (txStageLog base s) u ∧ Armed base s u done d 196 := by
  have a : t.sp+192 = spot s 2096 := by rw [h.sp];exact plus _ 1904 192
  have b : t.sp+200 = spot s 2104 := by rw [h.sp];exact plus _ 1904 200
  have perm : t.mem.canWrite (t.sp+192) 8 = true := by
    rw [a,Quic.MessageHash.ARM64.writable h.stable.keep]
    exact e.stackWrite 2096 8 (by decide)
  have p46 := one (s:=t) (k:=46) (h.stable.code e) (by decide) h.pc h.live (dec46 (win os))
    (op46_eq _ _ (h.toHeld.aligned e) perm)
  let z47 := op46 t
  have c47 : z47.pc = base+188 := by
    change t.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have d1 : Changed s 2096 8 t.mem z47.mem := by
    unfold z47 op46
    simp only [a]
    exact stored e _ _ (by decide)
  obtain ⟨r1,g1⟩ := scratch e h.toHeld len d1 (by decide) (by decide)
  have p47 := one (s:=z47) (k:=47) (r1.code e) (by decide) c47 h.live (dec47 (win os)) (op47_eq _ _)
  let z48 := op47 z47
  have h1 : Held base s z48 done := ⟨g1,h.live,r1,h.sp,h.conn,h.space,h.client,h.server⟩
  have c48 : z48.pc = base+192 := by
    change z47.pc+4 = _
    rw [c47,BitVec.add_assoc];rfl
  have b' : z48.sp+200 = spot s 2104 := b
  have perm2 : z48.mem.canWrite (z48.sp+200) 8 = true := by
    rw [b',Quic.MessageHash.ARM64.writable h1.stable.keep]
    exact e.stackWrite 2104 8 (by decide)
  have p48 := one (s:=z48) (k:=48) (r1.code e) (by decide) c48 h.live (dec48 (win os))
    (op48_eq _ _ (h1.aligned e) perm2)
  let z49 := op48 z48
  have d2 : Changed s 2104 8 z48.mem z49.mem := by
    unfold z49 op48
    simp only [b']
    exact stored e _ _ (by decide)
  obtain ⟨r2,g2⟩ := scratch e h1 len d2 (by decide) (by decide)
  have c49 : z49.pc = base+196 := by
    change z48.pc+4 = _
    rw [c48,BitVec.add_assoc];rfl
  change Path _ _ t [⟨base+184,4,[(.write,t.sp+192,8)]⟩] z47 at p46
  change Path _ _ z48 [⟨base+192,4,[(.write,z48.sp+200,8)]⟩] z49 at p48
  rw [a] at p46
  rw [b'] at p48
  refine ⟨z49,p46.trans (p47.trans p48),⟨g2,h.live,r2,h.sp,h.conn,h.space,h.client,h.server⟩,
    c49,h.src,h.dest,?_⟩
  rw [wordKept e d2 (by decide) (by decide) (by decide)]
  change (t.mem.write64 (t.sp+192) (reg t 2)).read64 (spot s 2096) = _
  rw [a,word_roundtrip,h.amount]

end Quic.InitialInstall.ARM64
