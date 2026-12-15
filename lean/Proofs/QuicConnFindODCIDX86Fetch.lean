import Expected.QuicConnFindODCIDX86
import Proofs.QuicConnFindODCIDWords
import Proofs.QuicRd8X86_64

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}

theorem image_matches (os : OS) : rows.flatMap (fun (_, bytes, _) => bytes) = image os.profile := by
  cases os <;> decide +kernel


theorem bytes_cover_sites (os : OS) :
    rows.map (fun (off, bytes, _) => (off, bytes.length)) = instructionWidths os.profile := by
  cases os <;> decide +kernel

def Loaded (base : Word) (m : Mem) :=
  ∀ i, i < 201 → UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)) = (image .linuxX86)[i]!

structure Ready (base target : Word) (off : Nat) (s : Cpu) : Prop where
  loaded : Loaded base s.mem
  running : s.ms = none
  pc : s.rip = base + BitVec.ofNat 64 off
  separate : ∀ i, i < 201 → base + BitVec.ofNat 64 i ≠ target
  code : ∀ i, i < 201 → canonical (base + BitVec.ofNat 64 i) = true

theorem Ready.next {s t : Cpu} {off next : Nat} (f : Ready base target off s)
    (pc : t.rip = base + BitVec.ofNat 64 next) (live : t.ms = s.ms) (mem : t.mem = s.mem) :
    Ready base target next t :=
  ⟨mem ▸ f.loaded,live ▸ f.running,pc,f.separate,f.code⟩

theorem readyEntry {os : OS} {l : Load os.profile} {s : Invocation} (e : Entry os l s) :
    Ready l.actualEntry (l.actualCall+5) 0 s.cpu := by
  have size : (image os.profile).length = 201 := by cases os <;> rfl
  refine ⟨?_,e.running,by simpa using e.pc,fun i hi => Ne.symm (e.returnSeparate i (by omega)),
    fun i hi => (e.codeExecutable i (by omega)).2⟩
  intro i bound
  rw [e.code ⟨i,by omega⟩]
  have eq : image os.profile = image .linuxX86 := by cases os <;> rfl
  simp [eq,List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem
    (show i < (image .linuxX86).length by rw [←eq]; omega)]

theorem fetchAt {s : Cpu} {i : Instr}
    (n : Nat) (bytes : List UInt8) (bounded : n + bytes.length ≤ 201) (siteBounded : n < 201)
    (r : Ready base target n s)
    (select : rows.find? (fun row => row.1 == n) = some (n, bytes, i))
    (same : ∀ j, j < bytes.length → (image .linuxX86)[n+j]! = bytes[j]!) :
    fetch base s = some i := by
  have pc := r.pc
  unfold fetch
  rw [pc, BitVec.add_comm base, BitVec.add_sub_cancel]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega), select, Option.bind_some]
  have actual : (List.range bytes.length).map
      (fun j => UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 n + BitVec.ofNat 64 j))) = bytes := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, r.loaded _ (by omega), same j h2]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  simp [BitVec.add_comm (BitVec.ofNat 64 n) base, actual]

theorem stableImage {base output value : Val} {m : Mem} (loaded : Loaded base m)
    (apart : ∀ i j, i < 201 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    Loaded base (m.writeSize .q output value) := by
  intro i hi
  rw [writeOutput_frame _ _ _ _ (fun j hj => apart i j hi hj)]
  exact loaded i hi

theorem wordByte (m : Mem) (p w : Val) (i : Nat) (hi : i < 8) :
    (m.writeSize .q p w).read (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Mem.write, Mem.read, BitVec.add_assoc, ← BitVec.shiftRight_add]


inductive Prefix (base target : Word) : Cpu → Trace → Cpu → Prop where
  | done (s : Cpu) : Prefix base target s ⟨[],[]⟩ s
  | next {s t : Cpu} {i : Instr} {events : Trace}
      (running : s.ms = none) (notReturn : s.rip ≠ target)
      (loaded : fetch base s = some i)
      (remaining : Prefix base target (step i s) events t) :
      Prefix base target s ⟨⟨.fetch,s.rip,i.len⟩ :: events.fetches, observe s i ++ events.data⟩ t

theorem Prefix.append {s t u a d} (h : Prefix base target s a t) (r : Prefix base target t d u) :
    Prefix base target s (join a d) u := by
  induction h with
  | done => exact r
  | next live away loaded _ ih =>
    simp only [join,List.cons_append,List.append_assoc]
    exact .next live away loaded (ih r)

theorem Prefix.finish {s t a} (h : Prefix base target s a t) (pc : t.rip = target) :
    Fetched base target s a t := by
  induction h with
  | done => exact .done _ pc
  | next live away loaded _ ih => exact .next live away loaded (ih pc)

theorem one {s t : Cpu} {op : Instr} {off : Nat} {data : List Event}
    (f : Ready base target off s) (ok : off < 201) (opcode : fetch base s = some op)
    (obs : observe s op = data) (effect : step op s = t) :
    Prefix base target s (emit base [(off,op.len)] data) t := by
  rw [← effect,← obs]
  have away := f.separate off ok
  have step' := Prefix.next f.running (f.pc ▸ away : s.rip ≠ target) opcode (.done _)
  simpa only [f.pc,emit,List.map_cons,List.map_nil,List.append_nil] using step'

theorem qwordZero (a b : BitVec 64) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

theorem zero32 (a : Word) (f : Flags) :
    (Flags.sub .d a (0#64) f).zf = ((a.setWidth 32) == 0#32) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    BitVec.and_assoc]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_and, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  change (a.toNat &&& (2^32 - 1) = 0) ↔ a.toNat % 2^32 = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]


end Quic.ConnFindODCID.X86_64
