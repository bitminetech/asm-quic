import Proofs.QuicSendVNAlign
import Proofs.QuicInitialInstallARM64Select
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


def rxReloadLog (base : Address) (s : State) : List Event :=
  [⟨base+108,4,[(.read,spot s 2104,8)]⟩,⟨base+112,4,[]⟩]

theorem rxReload (e : Entry os base s) (h : Held base s t done) (pc : t.pc = base+108) :
    ∃ u, Path (win os) base t (rxReloadLog base s) u ∧ Held base s u done ∧ u.pc = base+164 := by
  have code := h.stable.code e
  have addr : t.sp+200 = spot s 2104 := by rw [h.sp];exact plus _ 1904 200
  have grant : t.mem.canRead (t.sp+200) 8 = true := by
    rw [addr];exact h.stable.keep.readable _ _ (e.stackRead 2104 8 (by decide))
  have p := one (s:=t) (k:=27) code (by decide) pc h.live (dec27 (win os)) (op27_eq _ _ (h.aligned e) grant)
  let v := op27 t
  change Path _ _ t [⟨base+108,4,[(.read,t.sp+200,8)]⟩] v at p
  rw [addr] at p
  have pc' : v.pc = base+112 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=v) (k:=28) code (by decide) pc' h.live (dec28 (win os)) (op28_eq _ _)
  refine ⟨_,p.trans q,⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩,?_⟩
  change v.pc+52 = _;rw [pc',BitVec.add_assoc];rfl

def txReloadLog (base : Address) (s : State) : List Event :=
  [⟨base+216,4,[(.read,spot s 2104,8)]⟩,⟨base+220,4,[]⟩]

theorem txReload (e : Entry os base s) (h : Held base s t done) (pc : t.pc = base+216) :
    ∃ u, Path (win os) base t (txReloadLog base s) u ∧ Held base s u done ∧ u.pc = base+272 := by
  have code := h.stable.code e
  have addr : t.sp+200 = spot s 2104 := by rw [h.sp];exact plus _ 1904 200
  have grant : t.mem.canRead (t.sp+200) 8 = true := by
    rw [addr];exact h.stable.keep.readable _ _ (e.stackRead 2104 8 (by decide))
  have p := one (s:=t) (k:=54) code (by decide) pc h.live (dec54 (win os)) (op54_eq _ _ (h.aligned e) grant)
  let v := op54 t
  change Path _ _ t [⟨base+216,4,[(.read,t.sp+200,8)]⟩] v at p
  rw [addr] at p
  have pc' : v.pc = base+220 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=v) (k:=55) code (by decide) pc' h.live (dec55 (win os)) (op55_eq _ _)
  refine ⟨_,p.trans q,⟨h.data,h.live,h.stable,h.sp,h.conn,h.space,h.client,h.server⟩,?_⟩
  change v.pc+52 = _;rw [pc',BitVec.add_assoc];rfl
end Quic.InitialInstall.ARM64
