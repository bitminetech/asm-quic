import Proofs.QuicConnTellRISCV64LookupReady

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine}
    {idx : Nat} {state : Quic.ConnTell.Cursor}

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

theorem AtLookup.writable (k : AtLookup a s) (g : Geometry .linuxRV a.b) : canWrite a.b (scratchAt .linuxRV a.b 24) 8 :=
  ⟨by decide,g.cellAligned (outputFit _) (by decide),.inr (.inr (g.frameWord (outputFit _) (by decide)))⟩

theorem AtLookup.context (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a) :
    ∃ ctx : StreamAt.RISCV64.Context, ctx.p = lookupState a s ∧ ctx.mapping = mapping a s ∧
      ctx.stack = childSP .linuxRV a.b := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+928) 8 := g.metadata (d := 928) (by decide)
  have gen := g.frameRead (inputFit _) (by decide)
  have al : (scratchAt .linuxRV a.b 16).toNat % 8 = 0 := g.cellAligned (inputFit _) (by decide)
  have dst := g.frameWord (outputFit _) (by decide)
  have ar := g.tableAlignment (d := 928) (by decide) (by decide)
  have rtable := e.reads _ k.frame (a.b.arena+928) 8 ⟨by decide,ar,.inl table⟩
  have rgen := e.reads _ k.frame (scratchAt .linuxRV a.b 16) 8 ⟨by decide,al,.inr (.inr (.inr (.inr gen)))⟩
  have apart := g.lookupState
  obtain ⟨misa,supervisor,machine,privilege,_⟩ := e.live _ k.frame
  obtain ⟨status,mode,reg,mprv,translation⟩ := e.translation s k.frame.regs
  refine ⟨{
    p := lookupState a s
    mapping := mapping a s
    footprint := a.footprint
    scope := lookupRAMScope a.b
    platform := z.ordinary _ k.frame
    wordPlatform := z.words _ k.frame
    separate := ?_
    pc := k.pc
    tableReg := k.base
    indexReg := k.slot
    outputReg := k.output
    linkReg := k.link
    stack := childSP .linuxRV a.b
    stackReg := k.sp
    stackAligned := g.nested_aligned
    targetAligned := lookupResume e
    misa := misa
    supervisor := supervisor
    machine := machine
    privilege := privilege
    mstatus := ⟨status,reg,mprv⟩
    mode := ⟨mode,translation⟩
    tableAligned := ar
    tableExtent := subvalid g.state table
    tableReadable := fun _ h => e.readable _ (.inl (offset_in g.state table h))
    outputTable := fun v hv ht => apart v hv (submem table ht)
    inputAligned := al
    inputExtent := subvalid g.stack gen
    inputReadable := fun _ h => e.readable _ (.inr (.inr (.inr (.inr (offset_in g.stack gen h)))))
    outputInput := g.cellApart (outputFit _) (inputFit _) (by decide)
    outputAligned := g.cellAligned (outputFit _) (by decide)
    outputExtent := subvalid g.scratch dst
    codeExtent := z.valid
    codeExecutable := fun _ h => z.executable _ (offset_in z.valid (a := a.b.child .streamAt)
      (w := 20) (by simp [HeapAlloc.Registered.inside,lookupText]) h)
    outputCode := fun v hv hc => (z.fixed v hc).2.2 (submem dst hv)
    codeAligned := fun _ h => (lookupFetch z _ h).1
    codeScope := ?_
    code := z.fetch _ k.frame
    tableScope := .inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    tableLoad := ⟨_,rtable.1,rtable.2.1⟩
    tableUnmasked := rtable.2.2.1
    table := rfl
    loadScope := .inl ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    load := ⟨_,rgen.1,rgen.2.1⟩
    unmasked := rgen.2.2.1
    index := rfl
    output := e.words _ k.frame _ (k.writable g)
  },rfl,rfl,rfl⟩
  · intro j hj
    have away := e.writesApart _ _ (k.writable g) j hj
    rw [e.writeLinear _ _ (k.writable g) j hj] at away
    exact away
  · intro j hj
    have atPC := (lookupFetch z j hj).2
    exact ⟨.inr ⟨rfl,.inr rfl,.inl atPC⟩,.inr ⟨rfl,.inl rfl,.inl atPC⟩,
      .inr ⟨rfl,.inl rfl,.inr (by rw [BitVec.add_sub_cancel];exact atPC)⟩⟩

theorem AtLookup.establishEntry (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a)
    (data : LookupData .linuxRV a.b (bytes a s) idx) :
    ∃ ctx : StreamAt.RISCV64.Context, ctx.p = lookupState a s ∧ ctx.mapping = mapping a s ∧
      StreamAt.RISCV64.Entry (a.calls (lookupSite .linuxRV)) ⟨ctx,s⟩ ∧
      StreamAt.RISCV64.registered.publicKey (a.calls (lookupSite .linuxRV)) ⟨ctx,s⟩ =
        lookupKey .linuxRV a.b a.calls := by
  obtain ⟨ctx,h,m,sp⟩ := k.context e z
  refine ⟨ctx,h,m,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change s = ctx.p.entry
    rw [h];rfl
  · change ctx.p.pc = _
    rw [h];exact (lookupEntry e).symm
  · change ctx.p.pc.toNat % 4 = 0
    rw [h];exact z.aligned
  · dsimp only
    have words := k.input e.geometry data h m
    rw [h,m] at words
    simp only [lookupState] at words
    rw [h]
    dsimp only [lookupState]
    rw [(StreamAt.Registered.Input.mk.inj words).1,(StreamAt.Registered.Input.mk.inj words).2]
    obtain ⟨r,base,sz⟩ := data.layout
    exact ⟨r,by rw [base];exact k.arena,by rw [base];rfl,by rw [base,sz];exact e.geometry.lookupState⟩
  · change ctx.p.target = _
    rw [h];rfl
  · dsimp only
    rw [m,h,sp,childSP,show (Quic.Put24.Contract.Profile.linuxRV.stack) = 0 from rfl]
    rw [show ∀ v : Address, v - BitVec.ofNat 64 0 = v from fun v => BitVec.sub_zero v]
    exact e.located.lookupLinked e.link e.incoming.1 e.geometry (k.frame.lookupLinked e)
      (exec := fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
      (fun _ _ hit i hi => e.executable _ (offset_in e.geometry.code hit hi))
  · simp only [StreamAt.RISCV64.registered,lookupKey,h,sp,lookupState,lookupEntry e]
    rfl

end Quic.ConnTell.RISCV64
