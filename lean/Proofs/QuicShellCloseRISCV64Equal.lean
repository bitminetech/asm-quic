import Proofs.QuicShellCloseRISCV64Item

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


theorem samePatch (mem : u.mem = t.mem) (a x : Word) :
    (patchWord u a x).mem = (patchWord t a x).mem := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing t u with
  | nil => exact mem
  | cons i tail ih =>
    apply ih
    simp only [patchRAM,mem]

theorem verified (c : Layout) : (model c).Total := by
  apply Model.Loop.total rfl
  intro l p s w entry
  have e : Loaded c l p s := entry.loaded
  have size := entry.permitted.1
  have count : word s (c.physical 8) = BitVec.ofNat 64 w.sockets.length := Option.some.inj entry.count
  refine ⟨e.geometry,LoopState c p s w.sockets.length,
    ⟨finish e w size,setup e _ size count,?_⟩⟩
  intro i left t fd length state input valid ys post next
  change fd.toNat < 2^31 at valid
  have hi : i < w.sockets.length := by omega
  obtain ⟨u,pre,ready,arg,nr,same⟩ := prepare e state (by omega) (Option.some.inj input)
  have user := (ready.stable.controls .cur_privilege (by decide)).trans e.privilege
  let tail : List Action := [cpu .linuxRV p i 54 4 (.slot .write 8 8),
    cpu .linuxRV p i 58 4 .none,cpu .linuxRV p i 62 2 .none,cpu .linuxRV p i 64 4 .none]
  refine pre.thenRun (invoke (post := post) (xs := tail ++ ys) e.geometry ready.pc
    (syscall e ready.stable ready.pc) (noLanding e ready.stable) user nr arg valid ?_)
  intro v ok
  obtain ⟨resumeOK,answer⟩ := ready.resumeAt v
  obtain ⟨a,write,at58,stored⟩ := recordCode e resumeOK hi size answer
  obtain ⟨b,advance,atLoop,after⟩ := advanceSlot e at58 (by omega)
  have mem : b.mem = (patchWord t (c.physical (24 + 40 * i)) v).mem :=
    after.trans (stored.trans (samePatch (u := resume p u v) (t := t) same _ _))
  have byWord (off : Nat) : word b (c.physical off) =
      word (patchWord t (c.physical (24 + 40 * i)) v) (c.physical off) :=
    wordCongr (fun _ _ => by rw [mem])
  have base := wordsKeep e t v (i := i) (j := 24 + 40 * i) (by omega) (.inr ⟨rfl,by omega⟩)
  have kept : (model c).Keeps p i t b :=
    ⟨(congrArg some (byWord 0)).trans base.header,
     fun j hj => (congrArg some (byWord (16+40*j))).trans (base.descriptor j hj),
     fun j hj => (congrArg some (byWord (24+40*j))).trans (base.earlier j hj)⟩
  have report : (model c).Report p i ⟨v,0⟩ b :=
    ⟨⟨ok,by intro h;cases h⟩,v,congrArg some ((byWord (24 + 40 * i)).trans (wordWrite _ _ _)),
     fun _ => rfl⟩
  exact (write.append advance).thenRun (next b ⟨v,0⟩ atLoop kept report)

theorem linux_equal : LinuxExpected := fun c => (verified c).equal

#print axioms linux_equal

end Quic.ShellClose.RISCV64
