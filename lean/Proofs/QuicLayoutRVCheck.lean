import Proofs.QuicLayoutRVRun
import Proofs.QuicLayoutRVSafety

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

inductive Action
  | silent (i : SiteIndex)
  | field (i : SiteIndex) (offset : Nat)

def Action.event (c : Context) : Action → Observation
  | .silent i => plain c i
  | .field i n => readEvent c i c.configPtr n

def Action.legal : Action → Prop
  | .silent _ => True
  | .field _ n => n ∈ configOffsets ∧ n + 8 ≤ configPrefix

instance (a : Action) : Decidable a.legal := by
  cases a <;> unfold Action.legal <;> infer_instance

theorem siteBound (i : SiteIndex) : (site i).offset + 4 ≤ (fetchImage .linuxRV).length := by
  have all : instructionSites.all (fun r => decide (r.offset + 4 ≤ (fetchImage .linuxRV).length)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ (siteListed i))

def Checked (xs : List Action) (bound : Nat) : Prop :=
  xs.length ≤ bound ∧ xs.all (fun a => decide a.legal) = true

instance (xs : List Action) (n : Nat) : Decidable (Checked xs n) := by
  unfold Checked
  infer_instance

theorem Checked.join {xs ys : List Action} {m n : Nat}
    (a : Checked xs m) (b : Checked ys n) : Checked (xs ++ ys) (m+n) :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add a.1 b.1,
    by rw [List.all_append, a.2, b.2]; rfl⟩

theorem Checked.safe {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) {xs : List Action} {n : Nat}
    (ok : Checked xs n) : ∀ o ∈ xs.map (Action.event entry.context), SafeObservation load entry o := by
  intro o member
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  have legal := of_decide_eq_true (List.all_eq_true.mp ok.2 a ha)
  cases a with
  | silent i => exact safeSilent h (site i) (siteBound i)
  | field i off => exact safeConfig h (site i) (siteBound i) off legal.1 legal.2 room

theorem Action.public_event {c d : Context} (k : key c = key d) (a : Action) :
    a.event c = a.event d := by
  have pc : c.pc = d.pc := congrArg Registered.Public.entry k
  have ptr : c.configPtr = d.configPtr := congrArg Registered.Public.configBase k
  cases a <;> simp only [event, plain, readEvent, certifiedObservation, addressAt, pc, ptr]

structure Check where
  passes : Prop
  path : List Action

def Check.seq (a b : Check) : Check := by
  classical
  exact ⟨a.passes ∧ b.passes, a.path ++ if a.passes then b.path else []⟩

/-- A validation block either retains its live registers at the next check
or transfers to the invalid-config return without writing any memory. -/
def Block (c : Context) (start finish : Nat) (pre post : RAMMachine → Prop)
    (test : Check) (bound : Nat) : Prop :=
  Checked test.path bound ∧
  ∀ s, AtSite c s start → pre s → ∃ t, BeforeReturn s (test.path.map (Action.event c)) t ∧
    t.mem = s.mem ∧ (test.passes → AtSite c t finish ∧ post t) ∧
    (¬ test.passes → AtSite c t 290)

theorem Block.seq {c : Context} {i j k : Nat} {p q r : RAMMachine → Prop}
    {a b : Check} {m n : Nat} (x : Block c i j p q a m) (y : Block c j k q r b n) :
    Block c i k p r (a.seq b) (m+n) := by
  classical
  unfold Check.seq
  by_cases ok : a.passes
  · rw [if_pos ok]
    refine ⟨x.1.join y.1, ?_⟩
    intro s hs regs
    obtain ⟨t, first, mem, nextSite, _⟩ := x.2 s hs regs
    obtain ⟨u, second, mem', yes, no⟩ := y.2 t (nextSite ok).1 (nextSite ok).2
    rw [List.map_append]
    exact ⟨u, first.join second, mem'.trans mem, fun h => yes h.2, fun h => no (fun e => h ⟨ok,e⟩)⟩
  · rw [if_neg ok, List.append_nil]
    refine ⟨⟨Nat.le_trans x.1.1 (Nat.le_add_right ..), x.1.2⟩, ?_⟩
    intro s hs regs
    obtain ⟨t, run, mem, _, fail⟩ := x.2 s hs regs
    exact ⟨t, run, mem, fun h => (ok h.1).elim, fun _ => fail ok⟩

def word (n : Nat) := BitVec.ofNat 64 n

def args (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧ Arg.a2.read s = some c.outputPtr

def cfg (c : Context) := config (byteAt c c.configPtr)

theorem configLoad {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) {s : RAMMachine}
    (i : SiteIndex) (start : AtSite entry.context s (site i).offset)
    (read : Arg.a0.read s = some entry.context.configPtr) (dst : Arg) (n : Nat)
    (field : n ∈ configOffsets) (within : n+8 ≤ configPrefix) (aligned : n % 8 = 0)
    (ordinary : isReturn (site i).instruction = false)
    (instr : expand (site i).instruction = .LOAD (BitVec.ofNat 12 n, r 10, dst.index, false, 8))
    (off : (BitVec.ofNat 12 n).signExtend 64 = BitVec.ofNat 64 n) :
    BeforeReturn s [readEvent entry.context i entry.context.configPtr n]
      (writeAt entry.context s ((site i).offset + (site i).encoding.width) dst
        (word (readWord (byteAt entry.context entry.context.configPtr) n))) :=
  retireLoad h (site i) (siteListed i) start ordinary .a0 dst _ read _ n off
    (alignedWord _ h.configAligned _ aligned) (h.configWord n field (Nat.le_trans within room)) instr

theorem branchResult {c : Context} {s : RAMMachine} {j : Nat} {b : Bool} {ok : Prop}
    (atEnd : AtSite c s (if b then 290 else j)) (correct : ok ↔ b = false) :
    (ok → AtSite c s j) ∧ (¬ ok → AtSite c s 290) := by
  cases b <;> simp_all

theorem cfgBound (c : Context) (n : Nat) : readWord (byteAt c c.configPtr) n < 2^64 :=
  mappedWord_bound c _ _

theorem sized {n : Nat} (h : n < 2^64) : (word n).toNat = n := by
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem regLui {c : Context} {s : RAMMachine} {row : InstructionSite}
    (imm : BitVec 20) (dst : Arg)
    (instruction : expand row.instruction = .UTYPE (imm, dst.index, .LUI)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged c s (row.offset + row.encoding.width))
        ((imm ++ 0#12).signExtend 64)) := by
  rw [executeSite, instruction]
  exact lui _ imm dst

theorem regShift {c : Context} {s : RAMMachine} {row : InstructionSite}
    (imm : BitVec 6) (dst : Arg) (v : Address) (read : dst.read s = some v)
    (instruction : expand row.instruction = .SHIFTIOP (imm, dst.index, dst.index, .SLLI)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged c s (row.offset + row.encoding.width))
        (v <<< imm.toNat)) := by
  rw [executeSite, instruction]
  exact slli _ imm dst dst v ((readArg_atNext _ _ _).trans read)

end Quic.Layout.RISCV64
