import Proofs.QuicSendVNRISCV64Live
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

def Site (i : Nat) := i = 102 ∨ i = 232 ∨ i = 316
def delta (i : Nat) : BitVec 21 := if i = 102 then -46294 else if i = 232 then -46424 else -46508

theorem Site.op0 (q : Site i) : Certified (i+0) 2 (.STORE (112, rx 12, rx 2, 8)) := by
  rcases q with rfl|rfl|rfl
  · exact site102
  · exact site232
  · exact site316

theorem Site.obs0 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+0)) (i+0) t = touch base (i+0) true (a+112) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op2 (q : Site i) : Certified (i+2) 2 (.RTYPE (rx 10, rx 12, rx 12, .ADD)) := by
  rcases q with rfl|rfl|rfl
  · exact site104
  · exact site234
  · exact site318

theorem Site.obs2 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+2)) (i+2) t = quiet base (i+2) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op4 (q : Site i) : Certified (i+4) 2 (.STORE (120, rx 12, rx 2, 8)) := by
  rcases q with rfl|rfl|rfl
  · exact site106
  · exact site236
  · exact site320

theorem Site.obs4 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+4)) (i+4) t = touch base (i+4) true (a+120) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op6 (q : Site i) : Certified (i+6) 4 (.RTYPE (rx 11, rx 10, rx 12, .OR)) := by
  rcases q with rfl|rfl|rfl
  · exact site108
  · exact site238
  · exact site322

theorem Site.obs6 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+6)) (i+6) t = quiet base (i+6) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op10 (q : Site i) : Certified (i+10) 2 (.ITYPE (7, rx 12, rx 12, .ANDI)) := by
  rcases q with rfl|rfl|rfl
  · exact site112
  · exact site242
  · exact site326

theorem Site.obs10 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+10)) (i+10) t = quiet base (i+10) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op12 (q : Site i) : Certified (i+12) 2 (.BTYPE (12, rx 0, rx 12, .BNE)) := by
  rcases q with rfl|rfl|rfl
  · exact site114
  · exact site244
  · exact site328

theorem Site.obs12 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+12)) (i+12) t = quiet base (i+12) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op14 (q : Site i) : Certified (i+14) 2 (.ITYPE (112, rx 2, rx 12, .ADDI)) := by
  rcases q with rfl|rfl|rfl
  · exact site116
  · exact site246
  · exact site330

theorem Site.obs14 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+14)) (i+14) t = quiet base (i+14) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op16 (q : Site i) : Certified (i+16) 4 (.JAL (delta i, rx 1)) := by
  rcases q with rfl|rfl|rfl
  · exact site118
  · exact site248
  · exact site332

theorem Site.obs16 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+16)) (i+16) t = quiet base (i+16) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op20 (q : Site i) : Certified (i+20) 2 (.LOAD (120, rx 2, rx 10, false, 8)) := by
  rcases q with rfl|rfl|rfl
  · exact site122
  · exact site252
  · exact site336

theorem Site.obs20 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+20)) (i+20) t = touch base (i+20) false (a+120) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op22 (q : Site i) : Certified (i+22) 2 (.JAL (48, rx 0)) := by
  rcases q with rfl|rfl|rfl
  · exact site124
  · exact site254
  · exact site338

theorem Site.obs22 (q : Site i) (base : Address) (t : RAMMachine) :
    observe (offset base (i+22)) (i+22) t = quiet base (i+22) := by
  rcases q with rfl|rfl|rfl <;> rfl

theorem Site.op24 (q : Site i) : Certified (i+24) 2 (.LOAD (112, rx 2, rx 12, false, 8)) := by
  rcases q with rfl|rfl|rfl
  · exact site126
  · exact site256
  · exact site340

theorem Site.obs24 (q : Site i) (base : Address) (sp : HasWord t 2 a) :
    observe (offset base (i+24)) (i+24) t = touch base (i+24) false (a+112) 8 := by
  rw [← reg2 sp];rcases q with rfl|rfl|rfl <;> rfl

end Quic.SendVN.RISCV64
