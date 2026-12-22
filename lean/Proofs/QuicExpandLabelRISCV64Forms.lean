import Proofs.QuicExpandLabelRISCV64Live
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}

def Site (i : Nat) := i = 68 ∨ i = 226 ∨ i = 314 ∨ i = 442
def delta (i : Nat) : BitVec 21 :=
  if i = 68 then -2248 else if i = 226 then -2406 else if i = 314 then -2494 else -2622

theorem Site.op0 (q : Site i) : Certified (i+0) 4 (.STORE (576, rx 12, rx 2, 8)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site68
  · exact site226
  · exact site314
  · exact site442

theorem Site.obs0 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+0)) (i+0) t = touch base (i+0) true (a+576) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op4 (q : Site i) : Certified (i+4) 2 (.RTYPE (rx 10, rx 12, rx 12, .ADD)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site72
  · exact site230
  · exact site318
  · exact site446

theorem Site.obs4 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+4)) (i+4) t = quiet base (i+4) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op6 (q : Site i) : Certified (i+6) 4 (.STORE (584, rx 12, rx 2, 8)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site74
  · exact site232
  · exact site320
  · exact site448

theorem Site.obs6 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+6)) (i+6) t = touch base (i+6) true (a+584) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op10 (q : Site i) : Certified (i+10) 4 (.RTYPE (rx 11, rx 10, rx 12, .OR)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site78
  · exact site236
  · exact site324
  · exact site452

theorem Site.obs10 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+10)) (i+10) t = quiet base (i+10) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op14 (q : Site i) : Certified (i+14) 2 (.ITYPE (7, rx 12, rx 12, .ANDI)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site82
  · exact site240
  · exact site328
  · exact site456

theorem Site.obs14 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+14)) (i+14) t = quiet base (i+14) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op16 (q : Site i) : Certified (i+16) 2 (.BTYPE (14, rx 0, rx 12, .BNE)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site84
  · exact site242
  · exact site330
  · exact site458

theorem Site.obs16 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+16)) (i+16) t = quiet base (i+16) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op18 (q : Site i) : Certified (i+18) 2 (.ITYPE (576, rx 2, rx 12, .ADDI)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site86
  · exact site244
  · exact site332
  · exact site460

theorem Site.obs18 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+18)) (i+18) t = quiet base (i+18) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op20 (q : Site i) : Certified (i+20) 4 (.JAL (delta i, rx 1)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site88
  · exact site246
  · exact site334
  · exact site462

theorem Site.obs20 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+20)) (i+20) t = quiet base (i+20) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op24 (q : Site i) : Certified (i+24) 4 (.LOAD (584, rx 2, rx 10, false, 8)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site92
  · exact site250
  · exact site338
  · exact site466

theorem Site.obs24 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+24)) (i+24) t = touch base (i+24) false (a+584) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op28 (q : Site i) : Certified (i+28) 2 (.JAL (50, rx 0)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site96
  · exact site254
  · exact site342
  · exact site470

theorem Site.obs28 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+28)) (i+28) t = quiet base (i+28) := by
  rcases q with rfl|rfl|rfl|rfl <;> rfl

theorem Site.op30 (q : Site i) : Certified (i+30) 4 (.LOAD (576, rx 2, rx 12, false, 8)) := by
  rcases q with rfl|rfl|rfl|rfl
  · exact site98
  · exact site256
  · exact site344
  · exact site472

theorem Site.obs30 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+30)) (i+30) t = touch base (i+30) false (a+576) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl|rfl <;> rfl

end Quic.ExpandLabel.RISCV64
