import Proofs.QuicLowSX86_64Steps
import Proofs.QuicLowSBaseline

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.X86_64

open X86
open Quic.Baseline (Address)

theorem scalarFrame (base : Address) (s : Cpu) (i : Nat) (hi : i < 52) :
    Frame s (scalar base s i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [scalar, atPC, write, cmp, setFlags, logical, Cpu.undefBit, branch, returned, store]
  all_goals
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro r h0 h1 h2 h3 h4 h5 h6 h7 h8
      cases r <;> first | rfl | contradiction
    · rfl

theorem scalarMemory (base : Address) (s : Cpu) (i : Nat) (hi : i < 52) :
    (scalar base s i).mem =
      match i with
      | 44 => (store s 0 .r11).mem
      | 45 => (store s 8 .r10).mem
      | 46 => (store s 16 .r9).mem
      | 47 => (store s 24 .r8).mem
      | _ => s.mem := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem scalarStack (base : Address) (s : Cpu) (i : Nat) (hi : i < 52) :
    (scalar base s i).regs.rsp = if i = 49 ∨ i = 51 then s.regs.rsp + 8 else s.regs.rsp := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem frameTrans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r a b c d e f g h i => (tu.1 r a b c d e f g h i).trans (st.1 r a b c d e f g h i),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have h := congrArg (fun t : Cpu =>
      {t with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}) tu.2.2.2
  exact h.trans st.2.2.2

theorem memoryOther (m : Mem) (p q v : Address) (n : Nat)
    (apart : ∀ i, i < n → q ≠ address p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [address] using apart 0 (by omega)
    · intro i hi
      have eq : address (p + 1) i = address p (i+1) := by
        simp [address, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [eq]
      exact apart (i+1) (by omega)

private theorem keepImage (base p v : Address) (m : Mem)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 198 → address base j ≠ address p i) :
    HasImage base (m.writeSize .q p v) := by
  intro j hj
  unfold Mem.writeSize
  rw [memoryOther, img j hj]
  intro i hi
  exact apart i hi j hj

def event (p : Public) (i : Nat) : Access :=
  let pc := address p.entry offsets[i]!
  if i < 4 then ⟨pc, some (address p.buffer (8*i), 8), none⟩
  else if i = 49 ∨ i = 51 then ⟨pc, some (p.stack, 8), none⟩
  else if 44 ≤ i ∧ i ≤ 47 then ⟨pc, none, some (address p.buffer (8*(i-44)), 8)⟩
  else ⟨pc, none, none⟩

def Plan (p : Public) : List Nat → Cpu → Cpu → Prop
  | [], s, t => s = t
  | i :: rest, s, t =>
    i < encodings.length ∧ s.rip = address p.entry offsets[i]! ∧
    (s.regs.rdi = p.buffer) ∧ (s.regs.rsp = p.stack) ∧
    Plan p rest (scalar p.entry s i) t

theorem observeScalar (p : Public) (s : Cpu) (i : Fin encodings.length)
    (pc : s.rip = address p.entry offsets[i.val]!)
    (buf : s.regs.rdi = p.buffer) (stack : s.regs.rsp = p.stack) :
    observe (inst i) s = event p i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 52 at hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [inst, observe, encodings, event, offsets, Ea.addr, Ea.offset, Regs.get,
    pc, buf, stack, address, Value.trunc, Size.mask, BitVec.and_allOnes, Scale.toVal]

theorem scalarLive (p : Public) (s : Cpu) (i : Nat) (hi : i < 52) :
    (scalar p.entry s i).ms = s.ms := by
  have h := congrArg Cpu.ms (scalarFrame p.entry s i hi).2.2.2
  exact h

def MemFrame (p : Public) (m n : Mem) : Prop :=
  HasImage p.entry n ∧
  (n.readSize .q p.stack = m.readSize .q p.stack) ∧
  (∀ a, ¬ (region p.buffer 32).Contains a → n.read a = m.read a)

theorem writeFrame (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (m : Mem) (v : Address) (k : Nat) (bound : k + 8 ≤ 32) (img : HasImage p.entry m) :
    MemFrame p m (m.writeSize .q (address p.buffer k) v) := by
  have codeSize : imageExtent os.profile = 198 := by cases os <;> rfl
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have inBuffer (j : Nat) (hj : j < 8) :
      (region p.buffer 32).Contains (address (address p.buffer k) j) := by
    have add : address (address p.buffer k) j = address p.buffer (k+j) := by
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [add]
    exact address_inside _ _ _ g.stateValid (by omega)
  refine ⟨keepImage _ _ _ _ img ?_, ?_, ?_⟩
  · intro i hi j hj e
    have hc := address_inside p.entry (imageExtent os.profile) j g.codeValid (by omega)
    exact g.separateCode _ (inBuffer i hi) (e ▸ hc)
  · apply Mem.readN_congr
    intro j hj
    change j < 8 at hj
    apply memoryOther
    intro i hi e
    have hs := address_inside p.stack os.profile.stack j g.stackValid (by omega)
    exact g.separateStack _ (inBuffer i hi) (e ▸ hs)
  · intro a apart
    apply memoryOther
    intro i hi e
    exact apart (e ▸ inBuffer i hi)

theorem planExec (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (rows : List Nat) (s t : Cpu) (plan : Plan p rows s t)
    (code : ∀ n ∈ offsets, canonical (address p.entry n) = true)
    (returnCanonical : canonical p.returnPC = true)
    (initial : HasImage p.entry s.mem) (live : s.ms = none)
    (stack : s.mem.readSize .q p.stack = p.returnPC) :
    Executes p.entry (rows.map (event p)) s t ∧ Frame s t ∧ MemFrame p s.mem t.mem := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := plan
    subst t
    exact ⟨.stop _, ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩,
      initial, rfl, fun _ _ => rfl⟩
  | cons row rows ih =>
    obtain ⟨bound, pc, ptr, rsp, plan⟩ := plan
    let i : Fin encodings.length := ⟨row, bound⟩
    let next := scalar p.entry s row
    have atCode : s.rip = address p.entry (offset i) := by
      simpa only [offset, getElem!_pos offsets row (show row < offsets.length from bound)] using pc
    have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
      rwa [rsp, stack]
    have memory : MemFrame p s.mem next.mem := by
      unfold next
      rw [scalarMemory _ _ _ bound]
      split
      · simpa only [store, ptr] using writeFrame os p g s.mem (reg s .r11) 0 (by decide) initial
      · simpa only [store, ptr] using writeFrame os p g s.mem (reg s .r10) 8 (by decide) initial
      · simpa only [store, ptr] using writeFrame os p g s.mem (reg s .r9) 16 (by decide) initial
      · simpa only [store, ptr] using writeFrame os p g s.mem (reg s .r8) 24 (by decide) initial
      · exact ⟨initial, rfl, fun _ _ => rfl⟩
    obtain ⟨steps, frame, final⟩ := ih next plan memory.1
      ((scalarLive _ _ _ bound).trans live) (memory.2.1.trans stack)
    refine ⟨?_, frameTrans (scalarFrame _ _ _ bound) frame,
      final.1, final.2.1.trans memory.2.1, fun q h => (final.2.2 q h).trans (memory.2.2 q h)⟩
    rw [List.map_cons, ← observeScalar p s i pc ptr rsp]
    apply Executes.next live (fetchImage _ _ i initial atCode)
    rw [scalar_step _ _ i atCode live code ret]
    exact steps

private theorem observePC (i : Instr) (s : Cpu) : (observe i s).pc = s.rip := by
  unfold observe
  split <;> rfl

theorem planSites {p : Public} {indices : List Nat} {s t : Cpu} (plan : Plan p indices s t) :
    ∀ i ∈ indices, i < encodings.length := by
  induction indices generalizing s with
  | nil => simp
  | cons j past ih =>
    obtain ⟨bound, _, _, _, tail⟩ := plan
    intro i mem
    rcases List.mem_cons.mp mem with eq | mem
    · simpa [eq] using bound
    · exact ih tail i mem

private theorem allOffsetsBounded : ∀ j : Fin offsets.length, offsets[j.val] < 198 := by decide

theorem planFootprint (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    {indices : List Nat} {s t : Cpu} (plan : Plan p indices s t) :
    ∀ e ∈ indices.map (event p), (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have ib := planSites plan i hi
  have off : offsets[i]! < 198 := by
    rw [getElem!_pos offsets i (show i < offsets.length from ib)]
    exact allOffsetsBounded ⟨i, ib⟩
  have codeSize : imageExtent os.profile = 198 := by cases os <;> rfl
  have stackSize : os.profile.stack = 8 := by cases os <;> rfl
  have pc : (event p i).pc = address p.entry offsets[i]! := by
    unfold event
    repeat first | rfl | split
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pc, codeSize]
    exact address_inside _ _ _ (by simpa only [codeSize] using g.codeValid) off
  · unfold event
    split
    · rename_i first
      exact Or.inl (access_inside _ _ _ _ g.stateValid (by decide) (by omega))
    · split
      · apply Or.inr ∘ Or.inl
        have h := access_inside p.stack os.profile.stack 0 8 g.stackValid (by decide) (by omega)
        simpa [address] using h
      · split <;> trivial
  · unfold event
    split
    · trivial
    · split
      · trivial
      · split
        · rename_i written
          exact access_inside _ _ _ _ g.stateValid (by decide) (by omega)
        · trivial
  · rw [pc]
    apply List.mem_map.mpr
    refine ⟨offsets[i]!, ?_, rfl⟩
    rw [getElem!_pos offsets i (show i < offsets.length from ib)]
    exact List.getElem_mem _

theorem uniqueReturn {base ret : Address} {s t u : Cpu} {xs ys : List Access}
    (first : Executes base xs s t) (second : Executes base ys s u)
    (left : t.rip = ret) (right : u.rip = ret)
    (firstBefore : ∀ e ∈ xs, e.pc ≠ ret) (secondBefore : ∀ e ∈ ys, e.pc ≠ ret) :
    xs = ys ∧ t = u := by
  induction first generalizing ys u with
  | stop s =>
    cases second with
    | stop => exact ⟨rfl, rfl⟩
    | @next _ before after inst _ _ _ =>
      exact (secondBefore (observe inst s) (List.mem_cons_self ..) ((observePC _ _).trans left)).elim
  | @next _ before after inst live fetched tail ih =>
    cases second with
    | stop => exact (firstBefore (observe inst before) (List.mem_cons_self ..) ((observePC _ _).trans right)).elim
    | next live' fetched' tail' =>
      have same := Option.some.inj (fetched.symm.trans fetched')
      subst same
      obtain ⟨traces, states⟩ := ih tail' left right
        (fun e h => firstBefore e (List.mem_cons_of_mem _ h))
        (fun e h => secondBefore e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (_ :: ·) traces, states⟩

end Quic.LowS.X86_64
