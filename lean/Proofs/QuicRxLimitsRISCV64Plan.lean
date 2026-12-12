import Proofs.QuicRxLimitsRISCV64Control

set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

inductive Location where
  | requestEnd | requestFinal | streamSeen | streamFinal | streamMax
  | connectionSeen | connectionMax | output

def Location.pointer (b : Buffers) : Location → Address
  | .requestEnd => address b.request 0
  | .requestFinal => address b.request 8
  | .streamSeen => address b.stream 320
  | .streamFinal => address b.stream 328
  | .streamMax => address b.stream 336
  | .connectionSeen => address b.connection 2136
  | .connectionMax => address b.connection 2128
  | .output => b.output

inductive Action where
  | load (dst base : Gpr) (off : BitVec 12) (loc : Location)
  | store (src base : Gpr) (off : BitVec 12) (loc : Location)
  | addImm (dst : Gpr) (src : Option Gpr) (imm : BitVec 12)
  | shift (dst src : Gpr) (imm : BitVec 6)
  | arith (dst lhs rhs : Gpr) (op : Arithmetic)
  | branch (kind : bop) (lhs rhs : Option Gpr) (disp : BitVec 13) (target : Nat)
  | jump (disp : BitVec 21) (target : Nat)
  | ret

def Action.instr : Action → instruction
  | .load dst base off _ => .LOAD (off, r base.idx, r dst.idx, false, 8)
  | .store src base off _ => .STORE (off, r src.idx, r base.idx, 8)
  | .addImm dst src off => .ITYPE (off, r (sourceIndex src), r dst.idx, .ADDI)
  | .shift dst src imm => .SHIFTIOP (imm, r src.idx, r dst.idx, .SRLI)
  | .arith dst lhs rhs op => .RTYPE (r rhs.idx, r lhs.idx, r dst.idx, op.op)
  | .branch kind lhs rhs disp _ => .BTYPE (disp, r (sourceIndex rhs), r (sourceIndex lhs), kind)
  | .jump disp _ => .JAL (disp, r 0)
  | .ret => .JALR (0, r 1, r 0)

def row : Nat → Nat × Action
  | 0 => (2, .load .x14 .x12 0 .requestEnd)
  | 2 => (4, .shift .x5 .x14 62)
  | 6 => (4, .branch .BNE (some .x5) none 90 96)
  | 10 => (2, .load .x15 .x12 8 .requestFinal)
  | 12 => (4, .load .x16 .x10 328 .streamFinal)
  | 16 => (4, .branch .BLTU (some .x16) (some .x14) 84 100)
  | 20 => (4, .load .x17 .x10 320 .streamSeen)
  | 24 => (2, .branch .BEQ (some .x15) none 16 40)
  | 26 => (2, .addImm .x5 none (-1))
  | 28 => (4, .branch .BEQ (some .x16) (some .x5) 8 36)
  | 32 => (4, .branch .BNE (some .x14) (some .x16) 68 100)
  | 36 => (4, .branch .BLTU (some .x14) (some .x17) 64 100)
  | 40 => (4, .load .x5 .x10 336 .streamMax)
  | 44 => (4, .branch .BLTU (some .x5) (some .x14) 52 96)
  | 48 => (4, .branch .BGEU (some .x17) (some .x14) 38 86)
  | 52 => (4, .arith .x5 .x14 .x17 .sub)
  | 56 => (4, .addImm .x6 (some .x11) 2047)
  | 60 => (4, .load .x7 .x6 89 .connectionSeen)
  | 64 => (2, .arith .x5 .x5 .x7 .add)
  | 66 => (4, .branch .BLTU (some .x5) (some .x7) 30 96)
  | 70 => (4, .load .x7 .x6 81 .connectionMax)
  | 74 => (4, .branch .BLTU (some .x7) (some .x5) 22 96)
  | 78 => (4, .store .x14 .x10 320 .streamSeen)
  | 82 => (4, .store .x5 .x6 89 .connectionSeen)
  | 86 => (2, .addImm .x5 none 0)
  | 88 => (2, .branch .BEQ (some .x15) none 14 102)
  | 90 => (4, .store .x14 .x10 328 .streamFinal)
  | 94 => (2, .jump 8 102)
  | 96 => (2, .addImm .x5 none 3)
  | 98 => (2, .jump 4 102)
  | 100 => (2, .addImm .x5 none 6)
  | 102 => (4, .store .x5 .x13 0 .output)
  | 106 => (2, .addImm .x10 none 0)
  | 108 => (2, .ret)
  | _ => (0, .ret)

def readValue (t : RAMMachine) (src : Option Gpr) : Word :=
  (getSource t src).getD 0

def regValue (t : RAMMachine) (reg : Gpr) : Word := (reg.get t).getD 0

def Ready (t : RAMMachine) (src : Option Gpr) : Prop :=
  getSource t src = some (readValue t src)

def RegReady (t : RAMMachine) (reg : Gpr) : Prop :=
  reg.get t = some (regValue t reg)

def Action.grant (a : Action) (s : Guest) (t : RAMMachine) : Prop :=
  match a with
  | .load _ base off loc => RegReady t base ∧
      regValue t base + sign_extend (m := 64) off = loc.pointer s.buffers
  | .store src base off loc => RegReady t src ∧ RegReady t base ∧
      regValue t base + sign_extend (m := 64) off = loc.pointer s.buffers
  | .addImm _ src _ => Ready t src
  | .shift _ src _ => RegReady t src
  | .arith _ lhs rhs _ => RegReady t lhs ∧ RegReady t rhs
  | .branch _ lhs rhs _ _ => Ready t lhs ∧ Ready t rhs
  | .jump _ _ | .ret => True

def Action.safe (a : Action) (i : Nat) (b : Buffers) : Prop :=
  match a with
  | .load _ _ _ loc => loc.pointer b ∈ readAddresses b
  | .store _ _ _ loc => loc.pointer b ∈ writeAddresses b
  | .branch _ _ _ off target => target ∈ sites ∧
      (BitVec.ofNat 64 i) + sign_extend (m := 64) off = BitVec.ofNat 64 target
  | .jump off target => target ∈ sites ∧
      (BitVec.ofNat 64 i) + sign_extend (m := 64) off = BitVec.ofNat 64 target
  | _ => True

def Action.effect (a : Action) (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (next : Address) :
    RAMMachine :=
  match a with
  | .load dst _ _ loc => update t dst (mappedBytes s.mapping (loc.pointer s.buffers) 8) next
  | .store src _ _ loc =>
    put (patchWord (put t .nextPC next) (s.physicalAt (loc.pointer s.buffers)) (regValue t src)) .PC next
  | .addImm dst src imm => update t dst (readValue t src + sign_extend (m := 64) imm) next
  | .shift dst src imm => update t dst (logicalShift (regValue t src) imm) next
  | .arith dst lhs rhs op => update t dst (op.apply (regValue t lhs) (regValue t rhs)) next
  | .branch kind lhs rhs _ target => setPCs t
      (if condition kind (readValue t lhs) (readValue t rhs) then address l.actualEntry target else next)
  | .jump _ target => setPCs t (address l.actualEntry target)
  | .ret => setPCs t (returnPC l)

def Action.obs (a : Action) (l : Load .linuxRV) (b : Buffers) (i width : Nat) : Access :=
  let base := event l.actualEntry i width
  match a with
  | .load _ _ _ loc => { base with read := some (loc.pointer b, 8) }
  | .store _ _ _ loc => { base with write := some (loc.pointer b, 8) }
  | _ => base

def expectedObservation (l : Load .linuxRV) (b : Buffers) (i : Nat) : Access :=
  (row i).2.obs l b i (row i).1

def scalarAt (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat) : RAMMachine :=
  (row i).2.effect l s t (address l.actualEntry (i+(row i).1))

theorem row_decodes (i : Nat) (found : i ∈ sites) :
    expandedAt i = some ((row i).1, (row i).2.instr) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem row_safe (b : Buffers) (i : Nat) (found : i ∈ sites) : (row i).2.safe i b := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [row, Action.safe, Location.pointer, readAddresses, writeAddresses]
  all_goals decide +kernel

private theorem addressAligned (base : Address) (i : Nat)
    (a : base.toNat % 8 = 0) (b : i % 8 = 0) : (address base i).toNat % 8 = 0 := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  omega

private theorem data_aligned {l s} (h : Loaded l s) (a : Address)
    (located : a ∈ readAddresses s.buffers ∨ a ∈ writeAddresses s.buffers) :
    a.toNat % 8 = 0 := by
  have req := h.geometry.requestAligned
  have str := h.geometry.streamAligned
  have con := h.geometry.connectionAligned
  have out := h.geometry.outputAligned
  simp only [publicKey] at req str con out
  simp only [readAddresses, writeAddresses, List.mem_cons, List.not_mem_nil, or_false] at located
  rcases located with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  all_goals first
    | exact addressAligned _ _ req (by decide)
    | exact addressAligned _ _ str (by decide)
    | exact addressAligned _ _ con (by decide)
    | exact out

private theorem Gpr.set_arch (q : Gpr) (s : RAMMachine) (v : Word) :
    q.set s v = put s q.arch (cast q.wordType.symm v) := by
  cases q <;> rfl

private theorem offset_destination (base : Address) {i target : Nat} {n : Nat} (d : BitVec n)
    (h : BitVec.ofNat 64 i + sign_extend (m := 64) d = BitVec.ofNat 64 target) :
    address base i + sign_extend (m := 64) d = address base target := by
  rw [address, address, BitVec.add_assoc, h]

def Action.isLoad : Action → Bool
  | .load .. => true
  | _ => false

def Action.isStore : Action → Bool
  | .store .. => true
  | _ => false

def Action.loadSnapshot (a : Action) (s : Guest) (t : RAMMachine) : Prop :=
  match a with
  | .load _ _ _ loc => WordUnchanged s t (loc.pointer s.buffers)
  | _ => True

theorem Action.loadSnapshot_of_memory (a : Action) (s : Guest) (t : RAMMachine)
    (same : t.mem = s.machine.mem) : a.loadSnapshot s t := by
  cases a <;> simp [Action.loadSnapshot, WordUnchanged, same]

theorem Action.loadSnapshot_of_nonload (a : Action) (s : Guest) (t : RAMMachine)
    (noLoad : a.isLoad = false) : a.loadSnapshot s t := by
  cases a <;> simp_all [Action.isLoad, Action.loadSnapshot]

theorem Action.memory_of_nonstore (a : Action) (l : Load .linuxRV) (s : Guest)
    (t : RAMMachine) (next : Address) (noStore : a.isStore = false) :
    (a.effect l s t next).mem = t.mem := by
  cases a <;> simp only [Action.isStore] at noStore
  all_goals first | contradiction | rfl | simp only [Action.effect, memUpdate]

theorem action_exec {l s} (h : Loaded l s) (t : RAMMachine) (i width : Nat) (a : Action)
    (inside : i ∈ sites) (atPC : t.regs.get? .PC = some (address l.actualEntry i))
    (loaded : ProtectedFrame s.footprint s.machine t)
    (encoding : expandedAt i = some (width, a.instr)) (safe : a.safe i s.buffers)
    (grant : a.grant s t) (snapshot : a.loadSnapshot s t) :
    Executes [a.obs l s.buffers i width] t (a.effect l s t (address l.actualEntry (i+width))) := by
  cases a <;> simp only [Action.obs, Action.effect, Action.safe, Action.grant, Action.instr] at *
  case load dst base off loc =>
    obtain ⟨ready, effective⟩ := grant
    let addr : Address := loc.pointer s.buffers
    have source := base.read t _ ready
    have stage : let staged := put t .nextPC (address l.actualEntry (i+width))
        (rX_bits (r base.idx)).run staged = .ok (regValue t base) staged :=
      base.read _ _ ((base.get_next ..).trans ready)
    have stepped := stepLoad h (i := i) (width := width) dst.arch dst.wordType loaded inside atPC
      encoding (regValue t base) addr effective safe snapshot (data_aligned h _ (.inl safe))
      source stage (fun m v => by cases dst <;> rfl) dst.reg_ne_next
    have advanced :
      advance t dst.arch (dst.wordType.symm ▸ mappedBytes s.mapping addr 8) (address l.actualEntry (i+width)) =
        update t dst (mappedBytes s.mapping addr 8) (address l.actualEntry (i+width)) := by
      cases dst <;> rfl
    rw [advanced] at stepped
    exact stepped
  case store src base off loc =>
    obtain ⟨value, ready, effective⟩ := grant
    let addr : Address := loc.pointer s.buffers
    have baseRead := base.read t _ ready
    have store := stepStore h (i := i) (width := width) loaded inside atPC encoding
      (regValue t base) addr (regValue t src) effective safe (data_aligned h _ (.inr safe))
      baseRead (base.read _ _ ((base.get_next ..).trans ready)) (src.read _ _ ((src.get_next ..).trans value))
    exact store
  case addImm dst src imm => exact stepAdd h dst src imm loaded inside atPC encoding _ grant
  case shift dst src imm => exact stepShift h dst src imm loaded inside atPC encoding _ grant
  case arith dst lhs rhs op =>
    exact stepArith h dst lhs rhs op loaded inside atPC encoding _ _ grant.1 grant.2
  case branch kind lhs rhs off target =>
    exact stepBranch h kind lhs rhs off loaded inside atPC encoding safe.1
      (offset_destination _ off safe.2) _ _ grant.1 grant.2
  case jump off target =>
    exact stepJump h off loaded inside safe.1 atPC encoding (offset_destination _ off safe.2)
  case ret => exact stepReturn h loaded inside atPC encoding

theorem action_protected {l s} (h : Loaded l s) (t : RAMMachine) (i : Nat)
    (a : Action) (next : Address) (safe : a.safe i s.buffers) :
    ProtectedFrame s.footprint t (a.effect l s t next) := by
  have regs (q : Gpr) (v : Word) : ProtectedFrame s.footprint t (update t q v next) := by
    rw [update, q.set_arch]
    exact frameAdvance _ _ _ _ _ q.scratch
  cases a with
  | store src base off loc =>
    have frameNext := frame_put s.footprint t .nextPC next (by simp [ScratchRegister])
    have patch := frame_patchWord s.footprint (put t .nextPC next)
      (s.physicalAt (loc.pointer s.buffers)) (regValue t src)
      (fun j hj => h.writableUnprotected _ safe j hj)
    exact frame_trans (frame_trans frameNext patch) (frame_put _ _ .PC _ (by simp [ScratchRegister]))
  | load dst => exact regs dst _
  | addImm dst => exact regs dst _
  | shift dst => exact regs dst _
  | arith dst => exact regs dst _
  | branch => exact frameSetPCs _ _ _
  | jump => exact frameSetPCs _ _ _
  | ret => exact frameSetPCs _ _ _

def Plan (l : Load .linuxRV) (s : Guest) : List Nat → RAMMachine → RAMMachine → Prop
  | [], beginning, ending => beginning = ending
  | i :: is, t, ending => t.regs.get? .PC = some (address l.actualEntry i) ∧
      (row i).2.grant s t ∧ Plan l s is (scalarAt l s t i) ending

def along (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (route : List Nat) : RAMMachine :=
  route.foldl (scalarAt l s) t

/-- Every store in the route precedes only non-load instructions. -/
def LoadsBeforeStores : List Nat → Bool
  | [] => true
  | i :: is =>
    (!(row i).2.isStore || is.all (fun j => !(row j).2.isLoad)) && LoadsBeforeStores is

theorem plan_exec {l s} (h : Loaded l s) (rows : List Nat) (valid : ∀ i ∈ rows, i ∈ sites)
    (t u : RAMMachine) (plan : Plan l s rows t u)
    (frame : ProtectedFrame s.footprint s.machine t)
    (ordered : LoadsBeforeStores rows = true)
    (snapshot : t.mem = s.machine.mem ∨ rows.all (fun i => !(row i).2.isLoad) = true) :
    Executes (rows.map (expectedObservation l s.buffers)) t u ∧
    ProtectedFrame s.footprint s.machine u := by
  induction rows generalizing t with
  | nil => exact ⟨plan ▸ .stop t, plan ▸ frame⟩
  | cons i rows ih =>
    obtain ⟨atPC, grant, tail⟩ := plan
    obtain ⟨headOrdered, tailOrdered⟩ := Bool.and_eq_true_iff.mp ordered
    have headSnapshot : (row i).2.loadSnapshot s t := by
      rcases snapshot with same | noLoads
      · exact Action.loadSnapshot_of_memory _ _ _ same
      · have noLoad := (List.all_eq_true.mp noLoads) i (by simp)
        exact Action.loadSnapshot_of_nonload _ _ _ (by simpa using noLoad)
    have tailSnapshot : (scalarAt l s t i).mem = s.machine.mem ∨
        rows.all (fun j => !(row j).2.isLoad) = true := by
      rcases Bool.or_eq_true_iff.mp headOrdered with noStore | noLoads
      · rcases snapshot with same | noLoads
        · exact .inl ((Action.memory_of_nonstore _ _ _ _ _ (by simpa using noStore)).trans same)
        · exact .inr (List.all_eq_true.mpr (fun j hj => List.all_eq_true.mp noLoads j (by simp [hj])))
      · exact .inr noLoads
    have member := valid i (by simp)
    have safe := row_safe s.buffers i member
    have run := action_exec h t i (row i).1 (row i).2 member atPC frame
      (row_decodes i member) safe grant headSnapshot
    have preserves := action_protected h t i (row i).2 (address l.actualEntry (i+(row i).1)) safe
    obtain ⟨rest, final⟩ := ih (fun j hj => valid j (by simp [hj])) _ tail
      (frame_trans frame preserves) tailOrdered tailSnapshot
    exact ⟨run.append rest, final⟩

end Quic.RxLimits.RISCV64
