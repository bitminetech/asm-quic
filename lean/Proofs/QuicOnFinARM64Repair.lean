import Proofs.QuicOnFinARM64Patch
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


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

structure Clean (s : State) (m : Memory) : Prop where
  stable : Stable s m
  frame : Outside (bottom s) 1968 s.mem.read8 m.read8

structure Ready (base : Address) (s t : State) (i : Nat) : Prop where
  pc : t.pc = base + (if i < 32 then 96 else 112)
  live : t.status = .Running
  sp : t.sp = work s
  wire : reg t 0 = atByte (reg s 0) i
  output : reg t 1 = work s
  next : reg t 9 = atByte (work s+32) i
  countLeft : reg t 10 = BitVec.ofNat 64 (32-i)
  clean : Clean s t.mem
  mac : collect t.mem.read8 (work s) 32 =
    (Quic.FinishedMac.reference (inputs (pointers base s) (count s) s.mem.read8)).mac
  copied : ∀ j < i, t.mem.read8 (atByte (work s+32) j) = s.mem.read8 (atByte (reg s 0) j)

def repairLog (base hash : Address) : List Event :=
  [⟨base+72,4,[(.write,hash,16)]⟩,⟨base+76,4,[(.write,hash+16,16)]⟩,
   ⟨base+80,4,[]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[]⟩,⟨base+92,4,[]⟩]

theorem repair (e : Entry os base s) (h : Returned base s t) :
    ∃ v, Path base t (repairLog base (tls s+616)) v ∧ Ready base s v 0 := by
  have patch : Patch s t t.mem 0 := ⟨Restored.zero _ _ _,h.stable⟩
  let z18 := t
  have pc18 := h.pc
  have a0 : reg t 22+0 = atByte (tls s+616) 0 := by
    rw [h.hash];rfl
  have g0 : z18.mem.canWrite (reg t 22+0) 8 = true := by
    rw [a0]
    exact (writable h.stable.keep _ _).trans (e.digestWrite 0 (by decide))
  have v0 : reg t 23 = s.mem.read64 (reg t 22+0) := by
    rw [a0];exact h.saved 0
  have r1 := Patch.next patch e a0 (by decide) v0
  have a1 : reg t 22+0+8 = atByte (tls s+616) 8 := by
    rw [h.hash,BitVec.add_assoc (tls s+616)];rfl
  have g1 : z18.mem.canWrite (reg t 22+0+8) 8 = true := by
    rw [a1]
    exact (writable h.stable.keep _ _).trans (e.digestWrite 1 (by decide))
  have v1 : reg t 24 = s.mem.read64 (reg t 22+0+8) := by
    rw [a1];exact h.saved 1
  have r2 := Patch.next r1 e a1 (by decide) v1
  have p18 := one (s:=z18) (k:=18) (h.stable.code e) (by decide) pc18 h.live dec18
    (op18_eq _ z18 g0 g1)
  let z19 := op18 z18
  have pc19 : z19.pc = base+76 := by
    change t.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have a2 : reg t 22+16 = atByte (tls s+616) 16 := by
    rw [h.hash];rfl
  have g2 : z19.mem.canWrite (reg t 22+16) 8 = true := by
    rw [a2]
    exact (writable r2.stable.keep _ _).trans (e.digestWrite 2 (by decide))
  have v2 : reg t 25 = s.mem.read64 (reg t 22+16) := by
    rw [a2];exact h.saved 2
  have r3 := Patch.next r2 e a2 (by decide) v2
  have a3 : reg t 22+16+8 = atByte (tls s+616) 24 := by
    rw [h.hash,BitVec.add_assoc (tls s+616)];rfl
  have g3 : z19.mem.canWrite (reg t 22+16+8) 8 = true := by
    rw [a3]
    exact (writable r2.stable.keep _ _).trans (e.digestWrite 3 (by decide))
  have v3 : reg t 26 = s.mem.read64 (reg t 22+16+8) := by
    rw [a3];exact h.saved 3
  have r4 := Patch.next r3 e a3 (by decide) v3
  have p19 := one (s:=z19) (k:=19) (r2.stable.code e) (by decide) pc19 h.live dec19
    (op19_eq _ z19 g2 g3)
  let z20 := op19 z19
  have pc20 : z20.pc = base+80 := by
    change z19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  have code : HasImage base z20.mem := r4.stable.code e
  have p20 := one (s:=z20) (k:=20) code (by decide) pc20 h.live dec20
    (op20_eq _ z20)
  let z21 := op20 z20
  have pc21 : z21.pc = base+84 := by
    change z20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=z21) (k:=21) code (by decide) pc21 h.live dec21
    (op21_eq _ z21)
  let z22 := op21 z21
  have pc22 : z22.pc = base+88 := by
    change z21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=z22) (k:=22) code (by decide) pc22 h.live dec22
    (op22_eq _ z22)
  let z23 := op22 z22
  have pc23 : z23.pc = base+92 := by
    change z22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  have p23 := one (s:=z23) (k:=23) code (by decide) pc23 h.live dec23
    (op23_eq _ z23)
  let v := op23 z23
  have data := recovered e.buffers r4.bytes h.result (fun _ hi => workSub e _ (inside (workSpace e).bound hi))
  have path := p18.trans (p19.trans (p20.trans (p21.trans (p22.trans p23))))
  change Path base t (repairLog base (reg t 22)) v at path
  rw [h.hash] at path
  refine ⟨v,path,?_,h.live,h.sp,?_,h.sp,?_,rfl,⟨r4.stable,data.1⟩,data.2,by intro i hi;omega⟩
  · change z23.pc+4 = base+96
    rw [pc23,BitVec.add_assoc];rfl
  · change reg t 21 = atByte (reg s 0) 0
    exact h.wire.trans (BitVec.add_zero _).symm
  · change t.sp+32 = _
    simp [atByte,h.sp]

end Quic.OnFin.ARM64
