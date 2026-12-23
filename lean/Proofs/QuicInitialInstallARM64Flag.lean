import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Reload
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


def flagLog (base a : Address) : List Event :=
  [⟨base+272,4,[(.read,a,8)]⟩,⟨base+276,4,[]⟩,⟨base+280,4,[(.write,a,8)]⟩,⟨base+284,4,[]⟩]

theorem flagPath (e : Entry os base s)
    (h : Held base s t (reference (input (pointers base s) (count s) s.mem.read8)).keys)
    (pc : t.pc = base+272) :
    ∃ u, Path (win os) base t (flagLog base (reg s 19+344)) u ∧ Written base s u ∧
      Post (bottom s) 2112 (pointers base s) (count s) s.mem.read8 u.mem.read8 := by
  have code := h.stable.code e
  have read : t.mem.canRead (reg t 20) 8 = true := by
    rw [h.space];exact h.stable.keep.readable _ _ e.flagsRead
  have p := one (s:=t) (k:=68) code (by decide) pc h.live (dec68 (win os)) (op68_eq _ _ read)
  let v := op68 t
  have c : v.pc = base+276 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=v) (k:=69) code (by decide) c h.live (dec69 (win os)) (op69_eq _ _)
  let w := op69 v
  have c' : w.pc = base+280 := by change v.pc+4 = _;rw [c,BitVec.add_assoc];rfl
  have ptr : reg w 20 = reg s 19+344 := h.space
  have write : w.mem.canWrite (reg w 20) 8 = true := by
    rw [ptr];change t.mem.canWrite _ _ = _
    rw [Quic.MessageHash.ARM64.writable h.stable.keep];exact e.flagsWrite
  have r := one (s:=w) (k:=70) code (by decide) c' h.live (dec70 (win os)) (op70_eq _ _ write)
  let z := op70 w
  let a := record (pointers base s)
  have loc : reg t 20 = a := h.space
  have effect : z.mem = t.mem.write64 a (t.mem.read64 a ||| 3) := by rw [← loc];rfl
  have away (x : Address) (far : ¬within a 8 x) : z.mem.cells x = t.mem.cells x := by
    rw [effect]
    apply write64_outside
    rintro i hi rfl
    have bound : a.toNat + 8 ≤ 2^64 := by
      have full : a.toNat + 496 ≤ 2^64 := e.buffers.space.bound
      omega
    exact far (inside bound hi)
  have stable : Stable s z.mem := by
    refine ⟨h.stable.keep.trans (store64 (keep _)),?_⟩
    intro x hx
    refine (away x ?_).trans (h.stable.frame x hx)
    rcases hx with f|saved
    · exact f.2.1
    intro hit
    apply e.buffers.space.apart x ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by decide : 8 ≤ 496) _)⟩
    rw [within,e.low]
    have := e.room
    omega
  have c'' : z.pc = base+284 := by change w.pc+4 = _;rw [c',BitVec.add_assoc];rfl
  have j := one (s:=z) (k:=71) (stable.code e) (by decide) c'' h.live (dec71 (win os)) (op71_eq _ _)
  change Path _ _ t [⟨base+272,4,[(.read,reg t 20,8)]⟩] v at p
  change Path _ _ w [⟨base+280,4,[(.write,reg w 20,8)]⟩] z at r
  rw [h.space] at p
  rw [ptr] at r
  refine ⟨_,p.trans (q.trans (r.trans j)),⟨?_,h.live,?_,stable⟩,?_⟩
  · change z.pc+4 = _;rw [c'',BitVec.add_assoc];rfl
  · change t.sp+96 = _
    rw [h.sp,spot,atByte,bottom,stack];bv_omega
  · change Post _ _ _ _ _ z.mem.read8
    apply finish e.buffers h.data.progress
    · rw [← wordRead,← wordRead,effect];exact word_roundtrip _ _ _
    · intro x hx;simp only [Memory.read8,away x hx]

#print axioms flagPath
end Quic.InitialInstall.ARM64
