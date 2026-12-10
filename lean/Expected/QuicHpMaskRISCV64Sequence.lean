import Expected.QuicHpMaskRISCV64Copy

noncomputable section
namespace Quic.HpMask.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Read and write grants for each scalar effect used by the fixed prefix and
spill-reload suffix. Values and effects are expressed in the ISA register and
virtual-memory interfaces. Word stores are ordinary mapped RAM patches. -/
inductive ScalarReady (s : RAMMachine) : instruction → RAMMachine → Prop where
  | addi (imm : BitVec 12) (src dst : regidx) (word : Address) (t : RAMMachine)
      (read : (rX_bits src).run s = .ok word s)
      (write : (wX_bits dst (word + sign_extend (m := 64) imm)).run s = .ok () t) :
      ScalarReady s (.ITYPE (imm, src, dst, .ADDI)) t
  | add (src1 src2 dst : regidx) (first second : Address) (t : RAMMachine)
      (read1 : (rX_bits src1).run s = .ok first s)
      (read2 : (rX_bits src2).run s = .ok second s)
      (write : (wX_bits dst (first + second)).run s = .ok () t) :
      ScalarReady s (.RTYPE (src2, src1, dst, .ADD)) t
  | load (imm : BitVec 12) (src dst : regidx) (word : Address) (t : RAMMachine)
      (read : (vmem_read src (sign_extend (m := 64) imm) 8 (.Load .Data)
        false false false).run s = .ok (.Ok word) s)
      (write : (wX_bits dst word).run s = .ok () t) :
      ScalarReady s (.LOAD (imm, src, dst, false, 8)) t
  | store (imm : BitVec 12) (src dst : regidx) (word physical : Address)
      (read : (rX_bits src).run s = .ok word s)
      (write : (vmem_write dst (sign_extend (m := 64) imm) 8 word (.Store .Data)
        false false false).run s = .ok (.Ok true) (patchWord s physical word)) :
      ScalarReady s (.STORE (imm, src, dst, 8)) (patchWord s physical word)

inductive SequenceReady (base : Address) : List Site → RAMMachine → RAMMachine → Prop where
  | nil (s : RAMMachine) : SequenceReady base [] s s
  | cons {site : Site} {rest : List Site} {s t u : RAMMachine} {scalar : instruction}
      (live : LiveSite base site s) (expanded : expand site.instr = .ExecuteAs scalar)
      (effects : ScalarReady (staged base site s) scalar t)
      (atNext : t.regs.get? .nextPC = some (fallthrough base site))
      (tail : SequenceReady base rest (put t .PC (fallthrough base site)) u) :
      SequenceReady base (site :: rest) s u

def prefixSites : List Site := sites.take 32
def restoreSites : List Site := (sites.drop 38).take 13
def stackPop : Site := ⟨116, .compressed 0x6169, .C_ADDI16SP 13⟩
def returnSite : Site := ⟨118, .compressed 0x8082, .C_JR (.Regidx 1)⟩

def prefixAndRestoreExpected : Prop :=
  ∀ base s t,
    (SequenceReady base prefixSites s t → Replay base s 32 t) ∧
    (SequenceReady base restoreSites s t → Replay base s 13 t)

def PopExpected : Prop :=
  ∀ base s sp, LiveSite base stackPop s → s.regs.get? .x2 = some sp →
    Replay base s 1 (loaded base stackPop s .x2 (sp + 208#64))

def returnState (base : Address) (s : RAMMachine) (target : Address) : RAMMachine :=
  put (put (staged base returnSite s) .nextPC target) .PC target

def ReturnExpected : Prop :=
  ∀ base s target, LiveSite base returnSite s → s.regs.get? .x1 = some target →
    (currentlyEnabled .Ext_Zicfilp).run (staged base returnSite s) =
      .ok false (staged base returnSite s) →
    Sail.BitVec.access target 0 = 0#1 →
    Replay base s 1 (returnState base s target)

end Quic.HpMask.RISCV64
