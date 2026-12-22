import Proofs.QuicTlsHashARM64Registered
import Expected.QuicInitialDeriveARM64Program
namespace Quic.InitialDerive.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base a p : Address} {s t u : State}

variable {m : Memory} {k : Nat} {i : Instr}

variable {win : Bool}
theorem length (win : Bool) : (words win).length = 115 := by
  cases win <;> rfl

theorem HasImage.fetched (h : HasImage win base m) (fit : k < 115)
    (d : Arm64.decode (words win)[k]! = some i) :
    (wrapper win a).fetchMem m (offset base (4*k)) = some i := by
  have hk : k < (words win).length := by rwa [length]
  obtain ⟨al,ex,data⟩ := h ⟨k,hk⟩
  rw [getElem!_pos (words win) k hk] at d
  dsimp only at al ex data
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true,if_false,al,ex,Bool.not_true,data,d]
  rfl

theorem dec0 (win : Bool) : Arm64.decode (words win)[0]! = some (.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))) := by
  rw [show (words win)[0]! = 0xa9b97bfd by cases win <;> decide +kernel]
  rfl

theorem dec1 (win : Bool) : Arm64.decode (words win)[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) := by
  rw [show (words win)[1]! = 0x910003fd by cases win <;> decide +kernel]
  rfl

theorem dec2 (win : Bool) : Arm64.decode (words win)[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[2]! = 0xa90153f3 by cases win <;> decide +kernel]
  rfl

theorem dec3 (win : Bool) : Arm64.decode (words win)[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[3]! = 0xa9025bf5 by cases win <;> decide +kernel]
  rfl

theorem dec4 (win : Bool) : Arm64.decode (words win)[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[4]! = 0xa90363f7 by cases win <;> decide +kernel]
  rfl

theorem dec5 (win : Bool) : Arm64.decode (words win)[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[5]! = 0xa9046bf9 by cases win <;> decide +kernel]
  rfl

theorem dec6 (win : Bool) : Arm64.decode (words win)[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[6]! = 0xa90573fb by cases win <;> decide +kernel]
  rfl

theorem dec7 (win : Bool) : Arm64.decode (words win)[7]! = some (.addSubImm .W64 .SUB .sp .sp 288 false) := by
  rw [show (words win)[7]! = 0xd10483ff by cases win <;> decide +kernel]
  rfl

theorem dec108 (win : Bool) : Arm64.decode (words win)[108]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by
  rw [show (words win)[108]! = 0xa94573fb by cases win <;> decide +kernel]
  rfl

theorem dec109 (win : Bool) : Arm64.decode (words win)[109]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) := by
  rw [show (words win)[109]! = 0xa9446bf9 by cases win <;> decide +kernel]
  rfl

theorem dec110 (win : Bool) : Arm64.decode (words win)[110]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) := by
  rw [show (words win)[110]! = 0xa94363f7 by cases win <;> decide +kernel]
  rfl

theorem dec111 (win : Bool) : Arm64.decode (words win)[111]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) := by
  rw [show (words win)[111]! = 0xa9425bf5 by cases win <;> decide +kernel]
  rfl

theorem dec112 (win : Bool) : Arm64.decode (words win)[112]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) := by
  rw [show (words win)[112]! = 0xa94153f3 by cases win <;> decide +kernel]
  rfl

theorem dec113 (win : Bool) : Arm64.decode (words win)[113]! = some (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)) := by
  rw [show (words win)[113]! = 0xa8c77bfd by cases win <;> decide +kernel]
  rfl

theorem dec114 (win : Bool) : Arm64.decode (words win)[114]! = some (.ret (.gpr 30)) := by
  rw [show (words win)[114]! = 0xd65f03c0 by cases win <;> decide +kernel]
  rfl

end Quic.InitialDerive.ARM64
