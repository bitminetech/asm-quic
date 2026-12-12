import Proofs.QuicDerSigPutX86_64Prologue

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_zero address_add contains_address region slice callReturn)
open Quic.DerIntPut.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

abbrev integerGuest (g : Guest) (s : Cpu) : Guest := {g with cpu := s}

structure Called (os : OS) (l c : Load os.profile) (g : Guest) (u : Cpu) (t : Guest)
    (second : Bool) : Prop where
  loaded : Quic.DerIntPut.X86_64.Loaded os c (integerGuest g u)
  sameKey : Quic.DerIntPut.X86_64.key (os := os) c u =
    integerKey os.profile (key (os := os) l g) second (if second then 65 else 32)
  run : (Quic.DerIntPut.X86_64.registered os).run c (integerGuest g u)
    (Quic.DerIntPut.traceX86 (integerKey os.profile (key (os := os) l g) second
      (if second then 65 else 32))) t
  lifted : Executes l.actualEntry (nestedEntry l)
    (Quic.DerIntPut.traceX86 (integerKey os.profile (key (os := os) l g) second
      (if second then 65 else 32))) u t.cpu
  frame : Quic.DerIntPut.X86_64.Frame u t.cpu
  sp : t.cpu.regs.rsp = u.regs.rsp + 8
  live : t.cpu.ms = none

theorem invoke {os : OS} {l c : Load os.profile} {g : Guest} {u : Cpu}
    (entry : Loaded os l g) (second : Bool)
    (ce : c.actualEntry = nestedEntry l)
    (loaded : Quic.DerIntPut.X86_64.Loaded os c (integerGuest g u))
    (same : Quic.DerIntPut.X86_64.key (os := os) c u =
      integerKey os.profile (key (os := os) l g) second (if second then 65 else 32)) :
    ∃ t, Called os l c g u t second := by
  obtain ⟨t, run, live, _, sp, frame, _⟩ := Quic.DerIntPut.X86_64.witness loaded
  have valid : (region (nestedEntry l) 95).Valid := by cases os <;> exact entry.geometry.codeValid.2.1
  have apart : (region l.actualEntry imageX86_64.length).Disjoint (region (nestedEntry l) 95) := by
    cases os <;> exact entry.geometry.wrapperInteger
  have intRun := run.1
  change Quic.DerIntPut.X86_64.Executes c.actualEntry
    (Quic.DerIntPut.traceX86 (Quic.DerIntPut.X86_64.key (os := os) c u)) u t.cpu at intRun
  rw [ce, same] at intRun
  have lifted := liftInteger entry.geometry.codeValid.1 valid apart intRun
  change _ ∧ _ at run
  have run' : (Quic.DerIntPut.X86_64.registered os).run c (integerGuest g u)
      (Quic.DerIntPut.traceX86 (integerKey os.profile (key (os := os) l g) second
        (if second then 65 else 32))) t := by
    rw [← same]
    exact ⟨run.1, run.2⟩
  exact ⟨t, loaded, same, run', lifted, frame, sp, live⟩

def frameOf (os : OS) (p : Public) (a : Address) : Prop :=
  p.destination.Contains a ∨ (p.stackWritable os.profile).Contains a

theorem calleeFrame {os : OS} {l c : Load os.profile} {g : Guest} {u : Cpu} {t : Guest}
    {second : Bool} (_entry : Loaded os l g) (call : Called os l c g u t second) :
    let q := integerKey os.profile (key (os := os) l g) second (if second then 65 else 32)
    ByteFrame (fun a => (region q.dst 35).Contains a ∨ (region q.written 8).Contains a) u.mem t.cpu.mem := by
  dsimp only
  let p := Quic.DerIntPut.X86_64.key (os := os) c u
  have run := call.run
  rw [← call.sameKey] at run
  obtain ⟨_, _, _, _, _, memory⟩ := Quic.DerIntPut.X86_64.allRuns call.loaded run
  change t.cpu.mem = Quic.DerIntPut.X86_64.copyMem p u.mem (32-p.skip) at memory
  have cap := Quic.DerIntPut.X86_64.prefixSize_bound p
  have hn : p.prefixSize + (32-p.skip) ≤ 35 := by omega
  have frame := Quic.DerIntPut.X86_64.copyFrame p call.loaded.geometry u.mem (32-p.skip) hn
  rw [← memory] at frame
  have enlarged : ByteFrame (fun a => (region p.dst 35).Contains a ∨ (region p.written 8).Contains a) u.mem t.cpu.mem :=
    fun a h => frame a (fun inside => h (inside.imp (Quic.DerIntPut.contains_mono hn) id))
  have eq := call.sameKey
  change p = _ at eq
  rwa [eq] at enlarged

theorem widenedFrame {os : OS} {l c : Load os.profile} {g : Guest} {u : Cpu} {t : Guest}
    {second : Bool} (entry : Loaded os l g) (call : Called os l c g u t second) :
    ByteFrame (frameOf os (key (os := os) l g)) u.mem t.cpu.mem := by
  let p := key (os := os) l g
  let off := if second then 65 else 32
  let q := integerKey os.profile p second off
  have bound : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2
  obtain ⟨_, dst⟩ := integerDestinationFits entry.geometry bound second off
  obtain ⟨_, count⟩ := integerCountFits entry.geometry second off
  intro a outside
  exact calleeFrame entry call a (fun h => outside (h.elim
    (fun hd => .inl (dst a hd)) (fun hc => .inr (count a hc))))

theorem firstCall {os : OS} {l a b : Load os.profile} {g : Guest}
    (entry : Loaded os l g) (links : Linked l a b) :
    let t := prologueState l.actualEntry g.cpu
    ∃ w, Called os l a g t w false := by
  dsimp only
  let p := key (os := os) l g
  let frame := p.stackBase os.profile
  let t := prologueState l.actualEntry g.cpu
  let q := integerKey os.profile p false 32
  have start := prologueSegment entry
  have memory : t.mem = _ := start.memory
  have stack : t.regs.rsp = frame := start.sp
  have program : Quic.DerIntPut.X86_64.HasImage (nestedEntry l) t.mem := by
    apply integerImageFrame entry.integerImage start.frameMemory
    intro i hi inside
    have len : Quic.DerIntPut.imageExtent os.profile = 95 := by cases os <;> rfl
    have apart : (p.stack os.profile).Disjoint
        (region p.integerEntry (Quic.DerIntPut.imageExtent os.profile)) :=
      entry.geometry.privateWritable _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have valid := entry.geometry.codeValid.2.1
    rw [len] at valid apart
    exact apart _ (by cases os <;> exact stackWritableInside inside) (contains_address valid hi)
  have sameSource (a : Address) (ha : p.source.Contains a) : t.mem.read a = g.cpu.mem.read a :=
    start.frameMemory _ (fun h => (geometryValueSources entry.geometry).2.2 _
      (by cases os <;> exact stackWritableInside h) ha)
  have pc : a.actualEntry = t.rip := links.firstEntry.trans start.pc.symm
  have args : t.regs.rdi = q.src ∧ t.regs.rsi = q.dst ∧ t.regs.rdx = q.written ∧
      t.regs.rsp = q.stack ∧ t.mem.readSize .q t.regs.rsp = q.returnPC := by
    refine ⟨?_, start.destination, ?_, stack, ?_⟩
    · exact start.source.trans (address_zero p.src).symm
    · cases os <;> exact start.count
    · rw [stack, memory]
      apply readWordWrite
  obtain ⟨loaded, same⟩ := nestedLoad entry links false pc start.live program sameSource args
  exact invoke entry false links.firstEntry loaded same

end Quic.DerSigPut.X86_64
