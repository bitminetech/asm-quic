import Proofs.QuicInitialDeriveARM64Salt

namespace Quic.InitialDerive.ARM64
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


def saltReloadLog (base : Address) (s : State) : List Event :=
  [⟨base+124,4,[(.read,work s+392,8)]⟩,⟨base+128,4,[]⟩]

theorem saltReload (e : Entry os base s) (h : At base s t 124) :
    ∃ u, Path (win os) base t (saltReloadLog base s) u ∧ At base s u 180 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have aligned := workAlign e h.sp
  have read : t.mem.canRead (t.sp+392) 8 = true := by
    rw [h.sp,show work s+392 = spot s 1896 from workAdd s 392]
    exact h.fixed.read e (by decide)
  have pc31 : t.pc = base+124 := h.pc
  have p31 := one (s:=t) (k:=31) code (by decide) pc31 h.live (dec31 (win os))
    (op31_eq _ t aligned read)
  change Path (win os) base t [⟨base+124,4,[(.read,t.sp+392,8)]⟩] _ at p31
  rw [h.sp] at p31
  let z32 := op31 t
  have pc32 : z32.pc = base+128 := by
    change t.pc+4 = _
    rw [pc31,BitVec.add_assoc];rfl
  have p32 := one (s:=z32) (k:=32) code (by decide) pc32 h.live (dec32 (win os)) (op32_eq _ z32)
  let z45 := op32 z32
  have pc45 : z45.pc = base+180 := by
    change z32.pc+52 = _
    rw [pc32,BitVec.add_assoc];rfl
  exact ⟨z45,p31.trans p32,⟨pc45,h.live,h.sp,h.size,h.dst,h.cid,h.fixed⟩,rfl⟩

def cidReloadLog (base : Address) (s : State) : List Event :=
  [⟨base+256,4,[(.read,work s+392,8)]⟩,⟨base+260,4,[]⟩]

theorem cidReload (e : Entry os base s) (h : At base s t 256) :
    ∃ u, Path (win os) base t (cidReloadLog base s) u ∧ At base s u 312 ∧ u.mem = t.mem := by
  have code := h.fixed.code e
  have aligned := workAlign e h.sp
  have read : t.mem.canRead (t.sp+392) 8 = true := by
    rw [h.sp,show work s+392 = spot s 1896 from workAdd s 392]
    exact h.fixed.read e (by decide)
  have pc64 : t.pc = base+256 := h.pc
  have p64 := one (s:=t) (k:=64) code (by decide) pc64 h.live (dec64 (win os))
    (op64_eq _ t aligned read)
  change Path (win os) base t [⟨base+256,4,[(.read,t.sp+392,8)]⟩] _ at p64
  rw [h.sp] at p64
  let z65 := op64 t
  have pc65 : z65.pc = base+260 := by
    change t.pc+4 = _
    rw [pc64,BitVec.add_assoc];rfl
  have p65 := one (s:=z65) (k:=65) code (by decide) pc65 h.live (dec65 (win os)) (op65_eq _ z65)
  let z78 := op65 z65
  have pc78 : z78.pc = base+312 := by
    change z65.pc+52 = _
    rw [pc65,BitVec.add_assoc];rfl
  exact ⟨z78,p64.trans p65,⟨pc78,h.live,h.sp,h.size,h.dst,h.cid,h.fixed⟩,rfl⟩

end Quic.InitialDerive.ARM64
