import Expected.QuicOnAckARM64RetirementRequest

namespace Quic.OnAck.ARM64.Rebound

open Arm64
open Portable (retirementReturn retirementAccounting removalAck eligibleRetirement)

def retirementConnection (entry : Arm64.State) : Word :=
  reg entry 0#5 + entry.mem.read64 (reg entry 1#5)

def retirementPacket (entry : Arm64.State) : Word :=
  reg entry 0#5 + entry.mem.read64 (reg entry 1#5 + 8#64)

def retirementMode (entry : Arm64.State) : Word :=
  entry.mem.read64 (reg entry 1#5 + 16#64)

/-- View the decoded request as the original logical recovery inputs. This
view does not stand for an instruction in the callee. -/
def retirementView (entry : Arm64.State) : Arm64.State :=
  (entry.writeReg64 (.gpr 0#5) (retirementPacket entry)).writeReg64 (.gpr 19#5)
    (retirementConnection entry)

/-- Callee-side proof obligation, limited to the linked portable retirement
entry and its return. It establishes execution and preservation separately
from the ACK caller’s instruction proofs. -/
def RecordGoneAck (base target : Word) (Granted : Arm64.State → Prop)
    (ReadOnlyWord : Word → Prop) : Prop :=
  ∀ entry : Arm64.State, entry.status = .Running → entry.pc = target →
    reg entry 30#5 = addr base 0x1ec → retirementMode entry = 1#64 →
    eligibleRetirement (retirementView entry) →
    Granted entry → ∃ final events, Fetched (program base) entry events final ∧
      final.pc = addr base 0x1ec ∧ retirementReturn (retirementView entry) final ∧
      retirementAccounting (retirementView entry) final ∧
      (∀ a, ReadOnlyWord a → final.mem.read64 a = entry.mem.read64 a) ∧
      code base final.mem 0x1ec

def separateRequestWord (s : Arm64.State) (address : Word) : Prop :=
  ∀ k < 8, ∀ l < 24, address + BitVec.ofNat 64 k ≠
    recordGoneRequest s + BitVec.ofNat 64 l

structure RetirementInputApart (s : Arm64.State) : Prop where
  number : separateRequestWord s (reg s 0#5)
  info : separateRequestWord s (reg s 0#5 + 16#64)
  flight : separateRequestWord s (reg s 19#5 + 0x8b0#64)
  eliciting : separateRequestWord s (reg s 26#5 + 0x1e8#64)
  ranges : ∀ i < (reg s 22#5).toNat, ∀ j : Fin 2,
    separateRequestWord s (rangeAddress (reg s 21#5) i + BitVec.ofNat 64 (8 * j.val))

def RetirementLinkExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State) (Granted : Arm64.State → Prop)
    (ReadOnlyWord : Word → Prop),
    s.status = .Running → s.pc = addr base 0x1cc → RecordGoneSetupMemory base s →
    addr base 0x1e8 - 1656#64 = target → eligibleRetirement s → RetirementInputApart s →
    (∀ entry : Arm64.State, entry.pc = target → entry.sp = s.sp →
      entry.mem = recordGoneMemory s → reg entry 0#5 = reg s 27#5 →
      reg entry 1#5 = recordGoneRequest s → retirementConnection entry = reg s 19#5 →
      retirementPacket entry = reg s 0#5 → Granted entry) →
    RecordGoneAck base target Granted ReadOnlyWord →
    ∃ entry final events, Fetched (program base) s events final ∧
      entry.mem = recordGoneMemory s ∧ retirementConnection entry = reg s 19#5 ∧
      retirementPacket entry = reg s 0#5 ∧ retirementMode entry = 1#64 ∧
      final.pc = addr base 0x11c ∧ retirementReturn (retirementView entry) final ∧
      retirementAccounting s final ∧ removalAck final = removalAck s ∧
      (final.mem.read64 (reg s 0#5 + 16#64)).getLsbD 27 = (Portable.removalInfo s).getLsbD 27 ∧
      (∀ a, ReadOnlyWord a → final.mem.read64 a = entry.mem.read64 a)

end Quic.OnAck.ARM64.Rebound
