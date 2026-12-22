import Proofs.QuicFinishedMacARM64Resources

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

open Quic.ExpandLabel (collect collect_size)

abbrev salt (s t : State) := some (collect t.mem.read8 (spot s 1432) 32)
abbrev macMessage (s t : State) := some (collect t.mem.read8 (spot s 1488) 32)

structure Started (os : OS) (base : Address) (s t : State) : Prop where
  call : Direct.DirectCall (hmacPC (win os) base) (macLow s) (reg s 1) t (salt s t) (macMessage s t)
  link : t.readReg64 .lr = base+276
  data : Packed base s t.mem

def macLog (base : Address) : List Event :=
  [⟨base+256,4,[]⟩,⟨base+260,4,[]⟩,⟨base+264,4,[]⟩,⟨base+268,4,[]⟩,⟨base+272,4,[]⟩]

theorem Scratch.start (h : Scratch base s t) (e : Entry os base s) (g : Supply os base delta s) :
    ∃ u, Path (win os) base t (macLog base) u ∧ Started os base s u := by
  have code := h.data.stable.code e
  let z64 := t
  have pc64 : z64.pc = base+256 := h.pc
  have p64 := one (s:=z64) (k:=64) code (by decide) pc64 h.live (dec64 (win os))
    (op64_eq _ z64)
  let z65 := op64 z64
  have pc65 : z65.pc = base+260 := by
    change z64.pc+4 = _
    rw [pc64,BitVec.add_assoc];rfl
  have p65 := one (s:=z65) (k:=65) code (by decide) pc65 h.live (dec65 (win os))
    (op65_eq _ z65)
  let z66 := op65 z65
  have pc66 : z66.pc = base+264 := by
    change z65.pc+4 = _
    rw [pc65,BitVec.add_assoc];rfl
  have p66 := one (s:=z66) (k:=66) code (by decide) pc66 h.live (dec66 (win os))
    (op66_eq _ z66)
  let z67 := op66 z66
  have pc67 : z67.pc = base+268 := by
    change z66.pc+4 = _
    rw [pc66,BitVec.add_assoc];rfl
  have p67 := one (s:=z67) (k:=67) code (by decide) pc67 h.live (dec67 (win os))
    (op67_eq _ z67)
  let z68 := op67 z67
  have pc68 : z68.pc = base+272 := by
    change z67.pc+4 = _
    rw [pc67,BitVec.add_assoc];rfl
  have p68 := one (s:=z68) (k:=68) code (by decide) pc68 h.live (dec68 (win os))
    (op68_eq (win os) _ z68)
  let z69 := op68 (win os) z68
  have pc : z69.pc = hmacPC (win os) base := by
    change z68.pc+(if win os then -52080 else 56272) = _
    rw [pc68,hmacPC,Quic.ExpandLabel.ARM64.hmacPC,expandPC]
    cases win os <;> simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  have link : z69.readReg64 .lr = base+276 := by
    change z68.pc+4 = _
    rw [pc68,BitVec.add_assoc];rfl
  have eq (i : Nat) : atByte (macLow s) i = spot s (592+i) := plus _ 592 i
  have sp : t.sp = atByte (macLow s) 816 := by rw [h.sp,workSpot,eq]
  refine ⟨z69,p64.trans (p65.trans (p66.trans (p67.trans p68))),
    ⟨h.data.stable.area e g,h.data.stable.access e g,h.live,?_,?_,sp,?_,?_,?_,h.dst,
      collect_size _ _ _,collect_size _ _ _,?_,?_,?_⟩,link,h.data⟩
  · exact Stable.bodies (t:=z69) h.data.stable e g
  · rw [pc];exact (BitVec.add_zero _).symm
  · change t.sp+0 = _
    exact (BitVec.add_zero _).trans sp
  · change t.sp+56 = _
    rw [h.sp,eq];exact workAdd s 56
  · change t.sp+112 = _
    rw [h.sp,eq];exact workAdd s 112
  · rw [eq];exact encode e (m:=t.mem) (k:=1408) (by decide) h.data.headers.salt
  · rw [eq];exact encode e (m:=t.mem) (k:=1464) (by decide) h.data.headers.ikm
  · rw [eq];exact h.size

#print axioms Scratch.start

end Quic.FinishedMac.ARM64
