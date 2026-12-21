import Proofs.QuicStreamTellRISCV64RoomReady
import Proofs.QuicStreamTellRISCV64RoomNested
import Proofs.QuicStreamTellRISCV64Step
import Proofs.QuicStreamTellCalls

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {i : Fin 5}
    {q : Request} {state : Quic.StreamTell.State}

theorem addEven (x : Address) (n : Nat) (hx : x.toNat % 4 = 0) (hn : n % 2 = 0) :
    Sail.BitVec.access (x + BitVec.ofNat 64 n + 4) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  have : (4 : Address).toNat = 4 := rfl
  omega

theorem roomResume (e : Loaded l a) (j : Fin 5) :
    Sail.BitVec.access (continuation (a.calls (roomSite .linuxRV j))) 0 = 0#1 := by
  have even : ∀ n : Fin 5, callOffset (roomSite .linuxRV n) % 2 = 0 := by decide +kernel
  rw [continuation,e.located.call e.link e.incoming.1]
  exact addEven _ _ e.aligned (even j)

theorem AtRoom.context (k : AtRoom a s i) (e : Loaded l a) (z : RoomImage a)
    (data : RoomData .linuxRV a.b (bytes a s) q state) :
    ∃ ctx : Room.RISCV64.Context, ctx.p = roomState a s i ∧ ctx.mapping = mapping a s ∧
      ctx.stack = childSP .linuxRV a.b := by
  have g := e.geometry
  have wr := roomWrite g
  have out : (Region.mk (cell .linuxRV a.b 112) 8).Valid :=
    g.frameFit (d := 112) (by decide)
  have reserve : (Region.mk (cell .linuxRV a.b 136) 8).Valid :=
    g.frameFit (d := 136) (by decide)
  obtain ⟨size,count,_,offset⟩ := roomWords g data
  obtain ⟨misa,supervisor,machine,privilege,_⟩ := e.live _ k.frame
  obtain ⟨status,mode,reg,mprv,translation⟩ := e.translation s k.frame.regs
  refine ⟨{
    p := roomState a s i
    mapping := mapping a s
    footprint := a.footprint
    scope := roomRAMScope a.b
    platform := z.ordinary _ k.frame
    wordPlatform := z.words _ k.frame
    separate := ?_
    pc := k.pc
    actionsReg := k.actions
    reserveReg := k.reserve
    outputReg := k.out
    linkReg := k.link
    stack := childSP .linuxRV a.b
    stackReg := k.sp
    stackAligned := g.nested_aligned
    targetAligned := roomResume e i
    misa := misa
    supervisor := supervisor
    machine := machine
    privilege := privilege
    mstatus := ⟨status,reg,mprv⟩
    mode := ⟨mode,translation⟩
    actionsAligned := g.aligned a.b.actions (by simp)
    reserveAligned := g.cellAligned (d := 136) (by decide) (by decide)
    outputAligned := g.cellAligned (d := 112) (by decide) (by decide)
    actionsExtent := subvalid g.list g.headerInside
    reserveExtent := reserve
    outputExtent := out
    codeExtent := z.valid
    inputReadable := fun _ h => e.readable _ (.inr (.inr (.inl (offset_in g.list g.headerInside h))))
    reserveReadable := fun _ h => e.readable _ (.inr (.inr (.inr
      (offset_in g.stack (g.frameRead (d := 136) (by decide) (by decide)) h))))
    codeExecutable := fun _ h => z.executable _ (offset_in z.valid (a := a.b.child .room)
      (w := 48) (by simp [HeapAlloc.Registered.inside,roomText]) h)
    outputInput := fun _ _ u v => separated out (subvalid g.list g.headerInside)
      (g.cellList (d := 112) (by decide)) u v
    outputReserve := fun _ _ u v => separated out reserve
      (g.cellApart (d := 112) (w := 136) (by decide) (by decide) (by decide)) u v
    outputCode := ?_
    codeAligned := fun _ h => (roomFetch z _ h).1
    codeScope := ?_
    code := z.fetch _ k.frame
    loadScope := fun _ h => .inl ⟨rfl,h,rfl⟩
    load := ?_
    unmasked := fun _ h => (e.reads _ k.frame _ _ (roomRead g h)).2.2.1
    size := rfl
    count := rfl
    reserve := rfl
    header := Nat.le_trans g.header (Nat.le_of_eq size.symm)
    packed := ?_
    offset := offset
    output := e.words _ k.frame _ wr
  },rfl,rfl,rfl⟩
  · intro j hj
    have away := e.writesApart _ _ wr j hj
    rw [e.writeLinear _ _ wr j hj] at away
    exact away
  · intro j d hj hd
    refine separated out z.valid ?_ hj hd
    intro x hx any
    exact (z.fixed _ any).2.2.2 (submem (g.frameWord (off := 112) (w := 8) (by decide) (by decide)) hx)
  · intro j hj
    obtain ⟨_,full,low,high⟩ := roomFetch z j hj
    exact ⟨.inr ⟨rfl,full⟩,.inr ⟨rfl,low⟩,.inr ⟨rfl,high⟩⟩
  · intro v hv
    have rd := e.reads _ k.frame _ _ (roomRead g hv)
    exact ⟨_,rd.1,rd.2.1⟩
  · dsimp only [roomState]
    rw [size,count]
    have := data.packed
    omega

theorem AtRoom.establishEntry (k : AtRoom a s i) (e : Loaded l a) (z : RoomImage a)
    (data : RoomData .linuxRV a.b (bytes a s) q state) :
    ∃ ctx : Room.RISCV64.Context, ctx.p = roomState a s i ∧ ctx.mapping = mapping a s ∧
      Room.RISCV64.LoadedEntry (a.calls (roomSite .linuxRV i)) ⟨ctx,s⟩ ∧
      Room.RISCV64.registered.publicKey (a.calls (roomSite .linuxRV i)) ⟨ctx,s⟩ =
        roomKey .linuxRV a.b a.calls i := by
  obtain ⟨ctx,h,m,sp⟩ := k.context e z data
  have slot := e.located.window e.link e.incoming.1 e.geometry (roomSite .linuxRV i)
  have resumed := e.located.resume e.link e.incoming.1 e.geometry (roomSite .linuxRV i)
  refine ⟨ctx,h,m,⟨?_,?_,?_,?_,subvalid e.geometry.code slot,?_,?_⟩,?_⟩
  · change s = ctx.p.entry
    rw [h];rfl
  · change ctx.p.pc = _
    rw [h];exact (roomEntry e i).symm
  · change ctx.p.pc.toNat % 4 = 0
    rw [h];exact z.aligned
  · change ctx.p.target = _
    rw [h];rfl
  · dsimp only
    rw [m]
    exact fun _ hj => e.executable _ (offset_in e.geometry.code resumed hj)
  · change (Region.mk ctx.p.output 8).Disjoint _
    rw [h]
    exact e.located.protected e.link e.incoming.1 e.geometry _ (d := 112) (by decide)
  · simp only [Room.RISCV64.registered,roomKey,h,sp,roomState,roomEntry e]
    rfl

end Quic.StreamTell.RISCV64
