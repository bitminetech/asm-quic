import Proofs.QuicRangesAddX86Loss
import Proofs.QuicRangesAddX86FullAck
import Proofs.QuicRangesAddDeterministic

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)

set_option maxHeartbeats 2000000 in
/-- The linked x86-64 leaf has a fetched execution with the reference status, bytes and ABI
for every admitted request on the three registered platforms. -/
theorem registered_execution (os : OS) (load : Load os.profile) (s : Cpu)
    (entered : Entered (registered os) load s) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ (registered os).bound ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  let request := requestAt (memoryBytes s.mem) s.regs.rsi.toNat
  let count := RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat
  let rows := active (memoryBytes s.mem) s.regs.rdi.toNat
  by_cases invalid : ¬ RangesRemove.supportedCapacity request.capacity ∨
      request.capacity < count ∨ request.incoming.stop < request.incoming.start
  · obtain ⟨t, trace, run, bound, _, complete, abi, status, bytes⟩ := registered_invalid os load s entered invalid
    exact ⟨t, trace, run, Nat.le_trans bound (show 14 ≤ 256 by decide), complete, abi, status, bytes⟩
  have capacity : RangesRemove.supportedCapacity request.capacity := by
    exact Classical.byContradiction (fun unsupported => invalid (.inl unsupported))
  have fits : count ≤ request.capacity := Nat.le_of_not_gt (fun excess => invalid (.inr (.inl excess)))
  have ordered : ¬ request.incoming.stop < request.incoming.start := fun reverse => invalid (.inr (.inr reverse))
  have orderedRows : wellFormed rows := entered.2.activeOrder capacity fits
  obtain ⟨front, middle, tail, split, splice, earlier, touching, next, after⟩ :=
    exactSplice_window rows request.incoming orderedRows
  cases middle with
  | cons first rest =>
    have hit : let splice := exactSplice rows request.incoming; splice.first < splice.past := by
      dsimp only
      rw [splice]
      simp
    obtain ⟨t, trace, run, len, _, done, abi, status, bytes⟩ :=
      registered_exact_overlap os load s entered capacity fits ordered hit
    exact ⟨t, trace, run, len, done, abi, status, bytes⟩
  | nil =>
    have joined : rows = front ++ tail := by simpa only [List.append_nil] using split
    let index := front.length
    have prefixRows : rows.take index = front := by rw [joined]; simp [index]
    have tailRows : rows.drop index = tail := by rw [joined]; exact List.drop_left
    have indexBound : index ≤ count := by
      have len : rows.length = count := active_length _ _
      rw [joined, List.length_append] at len
      dsimp only [index]
      omega
    have precedes : ∀ r ∈ rows.take index, r.stop < request.incoming.start := by
      rw [prefixRows]
      exact earlier
    have gap : ∀ r, (rows.drop index).head? = some r →
        ¬ r.stop < request.incoming.start ∧ request.incoming.stop < r.start := by
      intro r hr
      rw [tailRows] at hr
      have valid : request.incoming.start ≤ r.stop := next r (by simpa only [List.nil_append] using hr)
      have h := after r (List.mem_of_getElem? ((List.head?_eq_getElem? (l := tail)).symm.trans hr))
      exact ⟨Nat.not_lt_of_ge valid, h⟩
    by_cases room : count < request.capacity
    · obtain ⟨t, trace, run, bound, complete, abi, status, bytes, _⟩ :=
        registered_insert os load s index entered capacity room ordered indexBound precedes gap
      exact ⟨t, trace, run, Nat.le_trans bound (show 80 ≤ 256 by decide), complete, abi, status, bytes⟩
    have full : count = request.capacity := Nat.le_antisymm fits (Nat.le_of_not_gt room)
    change request.capacity = 4 ∨ request.capacity = 6 at capacity
    rcases capacity with loss | ack
    · have fullLoss := full.trans loss
      have indexFits : index ≤ 4 := by rwa [fullLoss] at indexBound
      obtain ⟨t, trace, run, bound, _, complete, abi, status, bytes⟩ :=
        registered_full_loss os load s index entered fullLoss loss ordered indexFits precedes gap
      exact ⟨t, trace, run, bound, complete, abi, status, bytes⟩
    · have fullAck := full.trans ack
      have indexFits : index ≤ 6 := by rwa [fullAck] at indexBound
      obtain ⟨t, trace, run, bound, _, complete, abi, status, bytes⟩ :=
        registered_full_ack os load s index entered fullAck ack ordered indexFits precedes gap
      exact ⟨t, trace, run, Nat.le_trans bound (show 65 ≤ 256 by decide), complete, abi, status, bytes⟩

theorem registered_terminal (os : OS) (load : Load os.profile) (entry s : Cpu)
    (done : (registered os).complete load entry s) (o : Obs) (t : Cpu) :
    ¬ (registered os).step load entry s o t := transition_terminal done

theorem registered_completed (os : OS) :
    Completed (registered os) fun load s _ t =>
      (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  intro load s trace t entered candidate done
  obtain ⟨final, canonical, run, _, finish, abi, exactStatus, exactBytes⟩ :=
    registered_execution os load s entered
  have same := (complete_unique
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) run finish candidate done).2
  exact same ▸ ⟨abi, exactStatus, exactBytes⟩

theorem registered_terminates (os : OS) : Terminates (registered os) := by
  constructor
  · intro load s entered
    obtain ⟨t, trace, run, _, finish, _⟩ := registered_execution os load s entered
    exact ⟨trace, t, run, finish⟩
  · intro load s trace t entered candidate
    obtain ⟨final, canonical, run, bound, finish, _⟩ := registered_execution os load s entered
    obtain ⟨tail, eq, _⟩ := prefix_of_complete
      (step := (registered os).step load s) (done := (registered os).complete load s)
      transition_deterministic (registered_terminal os load s) run finish candidate
    rw [eq, List.length_append] at bound
    omega


section DecodeWidth

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- A definitionally equal decoder whose generated matcher uses the larger local elaboration budget. -/
private def checkedDecode : List UInt8 → Option Instr
  | 0x4c :: 0x8b :: 0x4e :: 0x10 :: _ => some ⟨.mov .q (.reg .r9) (.mem { base := some .rsi, disp := 16 }), 4⟩
  | 0x49 :: 0x83 :: 0xf9 :: 0x04 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm 0x4), 4⟩
  | 0x74 :: 0x0a :: _ => some ⟨.jcc .e 10, 2⟩
  | 0x49 :: 0x83 :: 0xf9 :: 0x06 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.imm 0x6), 4⟩
  | 0x0f :: 0x85 :: 0x0a :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 266, 6⟩
  | 0x0f :: 0xb6 :: 0x07 :: _ => some ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩
  | 0x4c :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r9), 3⟩
  | 0x0f :: 0x87 :: 0xfe :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 254, 6⟩
  | 0x48 :: 0x8b :: 0x56 :: 0x08 :: _ => some ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi, disp := 8 }), 4⟩
  | 0x48 :: 0x8b :: 0x36 :: _ => some ⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩
  | 0x48 :: 0x39 :: 0xd6 :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.reg .rdx), 3⟩
  | 0x0f :: 0x87 :: 0xee :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .a 238, 6⟩
  | 0x48 :: 0x8d :: 0x4f :: 0x08 :: _ => some ⟨.lea .q .rcx { base := some .rdi, disp := 8 }, 4⟩
  | 0x49 :: 0x89 :: 0xc0 :: _ => some ⟨.mov .q (.reg .r8) (.reg .rax), 3⟩
  | 0x49 :: 0xc1 :: 0xe0 :: 0x04 :: _ => some ⟨.shift .shl .q (.reg .r8) (.imm8 0x4), 4⟩
  | 0x49 :: 0x01 :: 0xc8 :: _ => some ⟨.bin .add .q (.reg .r8) (.reg .rcx), 3⟩
  | 0x4c :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩
  | 0x74 :: 0x47 :: _ => some ⟨.jcc .e 71, 2⟩
  | 0x48 :: 0x39 :: 0x71 :: 0x08 :: _ => some ⟨.bin .cmp .q (.mem { base := some .rcx, disp := 8 }) (.reg .rsi), 4⟩
  | 0x73 :: 0x06 :: _ => some ⟨.jcc .ae 6, 2⟩
  | 0x48 :: 0x83 :: 0xc1 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .rcx) (.imm 0x10), 4⟩
  | 0xeb :: 0xef :: _ => some ⟨.jmp (.rel (-17)), 2⟩
  | 0x4c :: 0x8b :: 0x11 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .rcx }), 3⟩
  | 0x49 :: 0x39 :: 0xd2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .rdx), 3⟩
  | 0x77 :: 0x33 :: _ => some ⟨.jcc .a 51, 2⟩
  | 0x49 :: 0x39 :: 0xf2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .rsi), 3⟩
  | 0x49 :: 0x0f :: 0x42 :: 0xf2 :: _ => some ⟨.cmov .b .q .rsi (.reg .r10), 4⟩
  | 0x4c :: 0x8b :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .rcx, disp := 8 }), 4⟩
  | 0x49 :: 0x39 :: 0xd3 :: _ => some ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩
  | 0x49 :: 0x0f :: 0x47 :: 0xd3 :: _ => some ⟨.cmov .a .q .rdx (.reg .r11), 4⟩
  | 0x4c :: 0x8d :: 0x49 :: 0x10 :: _ => some ⟨.lea .q .r9 { base := some .rcx, disp := 16 }, 4⟩
  | 0x4d :: 0x39 :: 0xc1 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .r8), 3⟩
  | 0x74 :: 0x71 :: _ => some ⟨.jcc .e 113, 2⟩
  | 0x49 :: 0x39 :: 0x11 :: _ => some ⟨.bin .cmp .q (.mem { base := some .r9 }) (.reg .rdx), 3⟩
  | 0x77 :: 0x6c :: _ => some ⟨.jcc .a 108, 2⟩
  | 0x4d :: 0x8b :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 8 }), 4⟩
  | 0x49 :: 0x83 :: 0xc1 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .r9) (.imm 0x10), 4⟩
  | 0xff :: 0xc8 :: _ => some ⟨.un .dec .d (.reg .rax), 2⟩
  | 0xeb :: 0xe3 :: _ => some ⟨.jmp (.rel (-29)), 2⟩
  | 0x74 :: 0x1f :: _ => some ⟨.jcc .e 31, 2⟩
  | 0xff :: 0xc0 :: _ => some ⟨.un .inc .d (.reg .rax), 2⟩
  | 0x4d :: 0x89 :: 0xc1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .r8), 3⟩
  | 0x49 :: 0x39 :: 0xc9 :: _ => some ⟨.bin .cmp .q (.reg .r9) (.reg .rcx), 3⟩
  | 0x74 :: 0x79 :: _ => some ⟨.jcc .e 121, 2⟩
  | 0x4d :: 0x8b :: 0x51 :: 0xf0 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := -16 }), 4⟩
  | 0x4d :: 0x8b :: 0x59 :: 0xf8 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := -8 }), 4⟩
  | 0x4d :: 0x89 :: 0x11 :: _ => some ⟨.mov .q (.mem { base := some .r9 }) (.reg .r10), 3⟩
  | 0x4d :: 0x89 :: 0x59 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .r9, disp := 8 }) (.reg .r11), 4⟩
  | 0x49 :: 0x83 :: 0xe9 :: 0x10 :: _ => some ⟨.bin .sub .q (.reg .r9) (.imm 0x10), 4⟩
  | 0xeb :: 0xe6 :: _ => some ⟨.jmp (.rel (-26)), 2⟩
  | 0x75 :: 0x70 :: _ => some ⟨.jcc .ne 112, 2⟩
  | 0x75 :: 0x04 :: _ => some ⟨.jcc .ne 4, 2⟩
  | 0x48 :: 0x83 :: 0xe9 :: 0x10 :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm 0x10), 4⟩
  | 0x4d :: 0x8b :: 0x50 :: 0xf0 :: _ => some ⟨.mov .q (.reg .r10) (.mem { base := some .r8, disp := -16 }), 4⟩
  | 0x4d :: 0x8b :: 0x58 :: 0xf8 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r8, disp := -8 }), 4⟩
  | 0x48 :: 0x8d :: 0x41 :: 0xf8 :: _ => some ⟨.lea .q .rax { base := some .rcx, disp := -8 }, 4⟩
  | 0x48 :: 0x29 :: 0xf8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩
  | 0x48 :: 0xc1 :: 0xe8 :: 0x04 :: _ => some ⟨.shift .shr .q (.reg .rax) (.imm8 0x4), 4⟩
  | 0x4c :: 0x8d :: 0x51 :: 0x10 :: _ => some ⟨.lea .q .r10 { base := some .rcx, disp := 16 }, 4⟩
  | 0x4d :: 0x39 :: 0xca :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r9), 3⟩
  | 0x74 :: 0x26 :: _ => some ⟨.jcc .e 38, 2⟩
  | 0x4d :: 0x39 :: 0xc2 :: _ => some ⟨.bin .cmp .q (.reg .r10) (.reg .r8), 3⟩
  | 0x74 :: 0x21 :: _ => some ⟨.jcc .e 33, 2⟩
  | 0x4d :: 0x8b :: 0x19 :: _ => some ⟨.mov .q (.reg .r11) (.mem { base := some .r9 }), 3⟩
  | 0x4d :: 0x89 :: 0x1a :: _ => some ⟨.mov .q (.mem { base := some .r10 }) (.reg .r11), 3⟩
  | 0x4d :: 0x89 :: 0x5a :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .r10, disp := 8 }) (.reg .r11), 4⟩
  | 0x49 :: 0x83 :: 0xc2 :: 0x10 :: _ => some ⟨.bin .add .q (.reg .r10) (.imm 0x10), 4⟩
  | 0xeb :: 0xda :: _ => some ⟨.jmp (.rel (-38)), 2⟩
  | 0x48 :: 0x89 :: 0x31 :: _ => some ⟨.mov .q (.mem { base := some .rcx }) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0x51 :: 0x08 :: _ => some ⟨.mov .q (.mem { base := some .rcx, disp := 8 }) (.reg .rdx), 4⟩
  | 0x88 :: 0x07 :: _ => some ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0xb8 :: 0x02 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 0x2), 5⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩
  | _ => none

/-- Every decoded instruction has a positive architectural length within its fetched suffix. -/
theorem decode_length {code : List UInt8} {ins : Instr} (h : decode code = some ins) :
    0 < ins.len ∧ ins.len ≤ code.length := by
  change checkedDecode code = some ins at h
  unfold checkedDecode at h
  split at h
  all_goals first | contradiction | (injection h with eq; subst ins; simp only [List.length_cons]; omega)

def scalarOp : Op → Bool
  | .mov _ (.reg _) (.reg _) | .mov _ (.mem _) (.reg _) | .mov _ (.reg _) (.mem _)
  | .mov _ (.reg _) (.imm _) | .movx .zero .d .b _ (.mem _)
  | .jcc .. | .lea .. | .cmov _ .q _ (.reg _) | .ret | .jmp (.rel _)
  | .shift .shl .q (.reg _) (.imm8 4) | .shift .shr .q (.reg _) (.imm8 4)
  | .un .dec .d (.reg _) | .un .inc .d (.reg _)
  | .bin .add _ (.reg _) (.reg _) | .bin .add _ (.reg _) (.imm _)
  | .bin .sub _ (.reg _) (.reg _) | .bin .sub _ (.reg _) (.imm _)
  | .bin .cmp _ (.reg _) (.reg _) | .bin .cmp _ (.reg _) (.imm _)
  | .bin .cmp _ (.mem _) (.reg _) | .bin .xor _ (.reg _) (.reg _) => true
  | _ => false

theorem decode_scalar {code : List UInt8} {ins : Instr} (h : decode code = some ins) :
    scalarOp ins.op = true := by
  change checkedDecode code = some ins at h
  unfold checkedDecode at h
  split at h <;> cases h <;> rfl

end DecodeWidth

/-- The observed instruction bytes stay inside the linked text loan on every prefix. -/
theorem registered_fetch_safe (os : OS) :
    AllRuns (registered os) fun load s trace _ =>
      ∀ o ∈ trace, safe os.profile image (memoryBytes s.mem) (layout load s) o.fetch := by
  intro load entry trace t entered run
  have codeValid : load.actualEntry.toNat + image.length ≤ 2^64 := entered.2.code
  change Chain (transition load.actualEntry (layout load entry).continuation) entry trace t at run
  clear entered
  have observations {s u : Cpu} {obs : List Obs}
      (chain : Chain (transition load.actualEntry (layout load entry).continuation) s obs u) :
      ∀ o ∈ obs, safe os.profile image (memoryBytes entry.mem) (layout load entry) o.fetch := by
    induction chain with
    | nil => simp
    | @next s a u tail t step next ih =>
      intro o seen
      rcases List.mem_cons.mp seen with eq | inTail
      · subst o
        obtain ⟨_, _, _, ins, fetched, rfl, _⟩ := step
        let off := (s.rip - load.actualEntry).toNat
        have len := decode_length fetched
        have bounds : 0 < ins.len ∧ off + ins.len ≤ image.length := by
          simp only [List.length_drop, List.length_map, List.length_range] at len
          change 0 < ins.len ∧ ins.len ≤ image.length - off at len
          omega
        have addr : s.rip = load.actualEntry + BitVec.ofNat 64 off := by
          dsimp [off]
          bv_omega
        have num : s.rip.toNat = load.actualEntry.toNat + off := by
          rw [addr]
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
            Nat.mod_eq_of_lt (by omega : load.actualEntry.toNat + off < 2^64)]
        change 0 < ins.len ∧ load.actualEntry.toNat ≤ s.rip.toNat ∧
          s.rip.toNat + ins.len ≤ load.actualEntry.toNat + image.length
        rw [num]
        omega
      · exact ih o inTail
  exact observations run

theorem registered_no_fault (os : OS) :
    AllRuns (registered os) fun _ _ _ t => t.ms = none := by
  intro load s trace t entered candidate
  obtain ⟨final, canonical, run, _, finish, finalABI, _, _⟩ := registered_execution os load s entered
  obtain ⟨_, _, suffix⟩ := prefix_of_complete
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) run finish candidate
  cases suffix with
  | nil => exact finalABI.2.2.1
  | next step _ => exact step.2.1

theorem registered_no_effects (os : OS) :
    AllRuns (registered os) fun _ _ trace _ => trace.flatMap Obs.effects = [] :=
  fun _ _ _ _ _ runs => fetched_effects_empty runs

end Quic.RangesAdd.X86_64
