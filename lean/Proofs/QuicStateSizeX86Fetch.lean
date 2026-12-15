import Expected.QuicStateSizeX86
import Proofs.QuicStateSizeContract
import Proofs.QuicStreamDropRxX86Memory
import Proofs.QuicLayoutX86Replay

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem image_partition :
    x86Sites.map (fun off => (decode ((x86Image.drop off).take (width off))).map (·.len)) =
      x86Sites.map (fun off => some (width off)) := by decide +kernel

theorem width_fits (off : Nat) (site : off ∈ x86Sites) : off + width off ≤ x86Image.length := by
  have both : ∀ i ∈ x86Sites, i + width i ≤ x86Image.length := by decide +kernel
  exact both off site

theorem fetchAt (base : Address) (s : Cpu) (off : Nat) (i : Instr)
    (loaded : readsImage s.mem.read base x86Image) (site : off ∈ x86Sites)
    (decoded : decode ((x86Image.drop off).take (width off)) = some i) :
    fetch base off s = some i := by
  have fit := width_fits off site
  have map : (List.range (width off)).map (fun j => UInt8.ofBitVec (s.mem.read (addr base (off + j)))) =
      (x86Image.drop off).take (width off) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
      rw [Nat.min_eq_left (by omega)]
    · intro j hj hj'
      have jFit : j < width off := by simpa only [List.length_map, List.length_range] using hj
      have bound : off + j < x86Image.length := by omega
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 (off + j))) = _
      rw [loaded _ bound]
  unfold fetch
  rw [map]
  exact decoded

def listedInstr : Nat → Instr
  | 0 => ⟨.push .q (.reg .rbx), 1⟩
  | 1 => ⟨.push .q (.reg .rbp), 1⟩
  | 2 => ⟨.push .q (.reg .r12), 2⟩
  | 4 => ⟨.push .q (.reg .r13), 2⟩
  | 6 => ⟨.push .q (.reg .r14), 2⟩
  | 8 => ⟨.push .q (.reg .r15), 2⟩
  | 10 => ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩
  | 14 => ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 17 => ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩
  | 22 => ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩
  | 27 => ⟨.mov .q (.mem {base := some .rsi}) (.imm 192), 7⟩
  | 34 => ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 8⟩
  | 42 => ⟨.call (.rel (-415)), 5⟩
  | 47 => ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 50 => ⟨.jcc .ne 8, 2⟩
  | 52 => ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩
  | 57 => ⟨.mov .q (.mem {base := some .rbx}) (.reg .rcx), 3⟩
  | 60 => ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩
  | 64 => ⟨.pop .q (.reg .r15), 2⟩
  | 66 => ⟨.pop .q (.reg .r14), 2⟩
  | 68 => ⟨.pop .q (.reg .r13), 2⟩
  | 70 => ⟨.pop .q (.reg .r12), 2⟩
  | 72 => ⟨.pop .q (.reg .rbp), 1⟩
  | 73 => ⟨.pop .q (.reg .rbx), 1⟩
  | _ => ⟨.ret, 1⟩

theorem decoded {off : Nat} (member : off ∈ x86Sites) :
    decode ((x86Image.drop off).take (width off)) = some (listedInstr off) := by
  have checked : ∀ i ∈ x86Sites, decode ((x86Image.drop i).take (width i)) = some (listedInstr i) :=
    by decide +kernel
  exact checked off member

private theorem deterministic {prog} {target : Address} {s t u : Cpu} {es fs}
    (left : Fetched prog s es t) (right : Fetched prog s fs u)
    (lp : t.rip = target) (rp : u.rip = target)
    (li : ∀ e ∈ es, e.pc ≠ target) (ri : ∀ e ∈ fs, e.pc ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (ri _ List.mem_cons_self lp)
  | next _ _ f _ ih =>
    cases right with
    | done => exact False.elim (li _ List.mem_cons_self rp)
    | next _ _ g tail =>
      cases f.symm.trans g
      obtain ⟨eq,h⟩ := ih tail lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩


theorem Segment.unique {prog s dest tr t tr' t'}
    (a : Segment prog s dest tr t) (b : Segment prog s dest tr' t') : tr = tr' ∧ t = t' := by
  exact deterministic a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2

theorem Fetched.append {b s t u xs ys} (x : Fetched b s xs t) (y : Fetched b t ys u) :
    Fetched b s (xs ++ ys) u := by
  induction x with
  | done => exact y
  | next l h f _ ih => exact .next l h f (ih y)

end Quic.StateSize.X86_64
