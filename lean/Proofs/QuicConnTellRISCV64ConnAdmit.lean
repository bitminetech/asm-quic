import Proofs.QuicConnTellRISCV64ConnReady

noncomputable section
namespace Quic.ConnTell.RISCV64
variable {closing : Bool}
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

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {out : Address}
    {q : Request} {state : Quic.ConnTell.Cursor}

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

theorem AtConn.writable (k : AtConn closing a s out) : canWrite a.b out 8 :=
  ⟨by decide,k.aligned,.inr (.inl k.dst)⟩

theorem AtConn.context (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a) :
    ∃ ctx : ConnHandle.RISCV64.Context, ctx.p = connState closing a s out ∧ ctx.mapping = mapping a s ∧
      ctx.stack = childSP .linuxRV a.b := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+912) 8 := g.metadata (d := 912) (by decide)
  have gen := g.generationInside
  have al : a.b.connection.toNat % 4 = 0 := by have := g.connectionAligned;omega
  have ar := g.tableAlignment (d := 912) (by decide) (by decide)
  have rtable := e.reads _ k.frame (a.b.arena+912) 8 ⟨by decide,ar,.inl table⟩
  have rgen := e.reads _ k.frame a.b.connection 4 ⟨by decide,al,.inl gen⟩
  have apart := g.handleSeparate k.dst
  obtain ⟨misa,supervisor,machine,privilege,_⟩ := e.live _ k.frame
  obtain ⟨status,mode,reg,mprv,translation⟩ := e.translation s k.frame.regs
  refine ⟨{
    p := connState closing a s out
    mapping := mapping a s
    footprint := a.footprint
    scope := connRAMScope a.b
    platform := z.ordinary _ k.frame
    wordPlatform := z.words _ k.frame
    separate := ?_
    pc := k.pc
    stateReg := k.base
    slotReg := k.slot
    outputReg := k.output
    linkReg := k.link
    stack := childSP .linuxRV a.b
    stackReg := k.sp
    stackAligned := g.nested_aligned
    targetAligned := connResume (closing := closing) e
    misa := misa
    supervisor := supervisor
    machine := machine
    privilege := privilege
    mstatus := ⟨status,reg,mprv⟩
    mode := ⟨mode,translation⟩
    tableAligned := ar
    tableExtent := subvalid g.state table
    tableReadable := fun _ h => e.readable _ (.inl (offset_in g.state table h))
    outputApartTable := fun v hv ht => apart v hv (submem table ht)
    generationAligned := al
    generationExtent := subvalid g.state gen
    generationReadable := fun _ h => e.readable _ (.inl (offset_in g.state gen h))
    outputApartGeneration := fun v hv ht => apart v hv (submem gen ht)
    outputAligned := k.aligned
    outputExtent := subvalid g.list k.dst
    codeExtent := z.valid
    codeExecutable := fun _ h => z.executable _ (offset_in z.valid (a := a.b.child .connHandle)
      (w := 52) (by simp [HeapAlloc.Registered.inside,connText]) h)
    outputCode := fun v hv hc => (z.fixed v hc).2.1 (submem k.dst hv)
    codeAligned := fun _ h => (connFetch z _ h).1
    codeScope := ?_
    code := z.fetch _ k.frame
    tableScope := .inl ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    tableLoad := ⟨_,rtable.1,rtable.2.1⟩
    tableUnmasked := rtable.2.2.1
    table := rfl
    generationScope := .inl ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    generationLoad := ⟨_,rgen.1,rgen.2.1⟩
    generationUnmasked := rgen.2.2.1
    generation := rfl
    output := e.words _ k.frame _ k.writable
  },rfl,rfl,rfl⟩
  · intro j hj
    have away := e.writesApart _ _ k.writable j hj
    rw [e.writeLinear _ _ k.writable j hj] at away
    exact away
  · intro j hj
    obtain ⟨_,full,low,high⟩ := connFetch z j hj
    exact ⟨.inr ⟨rfl,full⟩,.inr ⟨rfl,low⟩,.inr ⟨rfl,high⟩⟩

theorem AtConn.establishEntry (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a)
    (data : HandleData a.b (bytes a s) q) :
    ∃ ctx : ConnHandle.RISCV64.Context, ctx.p = connState closing a s out ∧ ctx.mapping = mapping a s ∧
      ConnHandle.RISCV64.Entry (a.calls (connSite .linuxRV closing)) ⟨ctx,s⟩ ∧
      ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV closing)) ⟨ctx,s⟩ =
        connKey .linuxRV closing a.b a.calls out := by
  obtain ⟨ctx,h,m,sp⟩ := k.context e z
  refine ⟨ctx,h,m,⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · change s = ctx.p.entry
    rw [h];rfl
  · change ctx.p.pc = _
    rw [h];exact (connEntry (closing := closing) e).symm
  · change ctx.p.pc.toNat % 4 = 0
    rw [h];exact z.aligned
  · dsimp only
    rw [k.input e.geometry data h m,h]
    exact data.layout k.dst _
  · change ctx.p.target = _
    rw [h];rfl
  · dsimp only
    rw [m,h]
    exact e.located.connLinked closing e.link e.incoming.1 e.geometry (k.frame.linked e)
      (exec := fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
      (fun _ _ hit i hi => e.executable _ (offset_in e.geometry.code hit hi)) k.dst
  · simp only [ConnHandle.RISCV64.registered,connKey,h,sp,connState,connEntry (closing := closing) e]
    rfl

end Quic.ConnTell.RISCV64
