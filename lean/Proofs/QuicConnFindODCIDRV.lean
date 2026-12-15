import Proofs.QuicConnFindODCIDRVFinish

noncomputable section
namespace Quic.ConnFindODCID.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {l : Load .linuxRV} {x : Invocation} {e : Entry l x} {s t : RAMMachine} {off : Nat}

theorem unique {target : Word} {a b : RAMMachine} {left right : Trace}
    (ha : Fetched target s left a) (hb : Fetched target s right b) :
    a = b ∧ left = right := by
  induction ha generalizing right b with
  | done s pc => cases hb with
    | done => exact ⟨rfl,rfl⟩
    | next loc other => exact (other (Option.some.inj (loc.symm.trans pc))).elim
  | next loc sep load run _ ih =>
    cases hb with
    | done _ pc => exact (sep (Option.some.inj (loc.symm.trans pc))).elim
    | next loc' _ load' run' rest =>
      cases Option.some.inj (loc.symm.trans loc')
      rw [load] at load'
      cases load'
      rw [run] at run'
      cases run'
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem execute (e : Entry l x) : registered.Run l x := by
  obtain ⟨s,pre,ready,inps⟩ := capacity e
  by_cases short : reader.capacity x.mapping x.buffers < 32
  · rw [if_pos short] at ready
    exact insufficient e short ready inps pre rfl
  rw [if_neg short] at ready
  have room := Nat.le_of_not_lt short
  obtain ⟨a,path,h,f,len⟩ := checkSize ready inps room
  by_cases bad : 20 < (reader.cid x.mapping x.buffers.cid).size
  · have hp : reader.path x.mapping x.buffers = .malformed := by simp [Read.path,short,bad]
    rw [if_pos bad] at h
    obtain ⟨t,last,out⟩ := miss h f.toSafe
    apply publishResult e (pre.append (path.append last)) out
    · simp only [key]
      rw [hp]; rfl
    · unfold key
      rw [hp]; rfl
  rw [if_neg bad] at h
  obtain ⟨d,tr,ok⟩ := readTable h f len
  let count := reader.count x.mapping x.buffers
  let cs := visits reader x.mapping x.buffers 0 count
  have hp : reader.path x.mapping x.buffers = .lookup cs := by
    rw [Read.path,if_neg short,if_neg bad,visits_initial _ _ _ e.layout.table]
  obtain ⟨t,tail,pub⟩ := (scan e room).execute 0 count d (Nat.zero_add count) ⟨ok,Nat.zero_add count⟩
  have start : Prefix (l.actualCall+4) x.cpu (startTrace .linuxRV l.actualEntry x.buffers) d :=
    pre.append (path.append tr)
  apply publishResult e (start.append tail) pub
  · simp only [key]
    rw [hp]; rfl
  · unfold key
    rw [hp,traced]
    simp only [join,List.append_assoc,cs]

theorem linux_equal : LinuxExpected := by
  apply Machine.sound
  · intro l s h
    simp only [registered] at h ⊢
    obtain ⟨h⟩ := h
    refine certify .linuxRV (key l s) reader s.mapping s.extents h.layout ?_
    simp only [key]
  · exact fun _ _ h => h.elim execute
  · intro l s es fs t u left right
    simp only [registered] at left right
    obtain ⟨cpu,events⟩ := unique left.2 right.2
    exact ⟨events,left.1.trans ((congrArg (fun q => {s with cpu := q}) cpu).trans right.1.symm)⟩

#print axioms linux_equal

end Quic.ConnFindODCID.RISCV64
