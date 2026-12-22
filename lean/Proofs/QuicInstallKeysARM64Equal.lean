import Proofs.QuicInstallKeysARM64Setup
namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Direction} {done : List UInt8}


def flagLog (base a : Address) : List Event :=
  [⟨base+80,4,[(.read,a,8)]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[(.write,a,8)]⟩]

theorem flagPath (e : Entry base s)
    (h : Returned base s t .tx (reference (input (pointers base s) s.mem.read8)).keys) :
    ∃ u, Path base t (flagLog base (record (pointers base s))) u ∧ Written base s u ∧
      reg u 0 = record (pointers base s)+368 ∧
      Post (bottom s) 1600 (pointers base s) s.mem.read8 u.mem.read8 := by
  have code := h.image e
  have read : t.mem.canRead (reg t 21) 8 = true := by
    rw [h.space];exact h.keep.readable _ _ e.flagsRead
  have write : t.mem.canWrite (reg t 21) 8 = true := by
    rw [h.space,Quic.MessageHash.ARM64.writable h.keep]
    exact e.flagsWrite
  have pc20 : t.pc = base+80 := h.pc
  have p20 := one (s:=t) (k:=20) code (by decide) pc20 h.live dec20 (op20_eq _ _ read)
  let v21 := op20 t
  have pc21 : v21.pc = base+84 := by
    change t.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=v21) (k:=21) code (by decide) pc21 h.live dec21 (op21_eq _ _)
  let v22 := op21 v21
  have pc22 : v22.pc = base+88 := by
    change v21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=v22) (k:=22) code (by decide) pc22 h.live dec22 (op22_eq _ _ write)
  let u := op22 v22
  have path : Path base t (flagLog base (reg t 21)) u := p20.trans (p21.trans p22)
  rw [h.space] at path
  let a := record (pointers base s)
  have effect : u.mem = t.mem.write64 a (t.mem.read64 a ||| 3) := by
    unfold a
    rw [← h.space];rfl
  have away (x : Address) (far : ¬within a 8 x) : u.mem.cells x = t.mem.cells x := by
    rw [effect]
    apply write64_outside
    rintro i hi rfl
    have bound : a.toNat + 8 ≤ 2^64 := by
      have full : a.toNat + 496 ≤ 2^64 := e.inputs.space.bound
      omega
    exact far (Quic.HkdfExtract.inside bound hi)
  refine ⟨u,path,⟨?_,h.sp,h.live,h.keep.trans path.keeps,?_,?_⟩,?_,?_⟩
  · change v22.pc+4 = _
    rw [pc22,BitVec.add_assoc];rfl
  · apply keptImage e
    intro x free sep
    exact (away _ (fun w => sep (.inl w))).trans (h.cells x ⟨free,sep⟩)
  · intro i hi
    refine (away _ ?_).trans (h.slots i hi)
    intro w
    have busy := slotBusy e hi
    apply busy
    apply (off e).mpr
    apply e.inputs.space.apart
    exact ⟨w.1,Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left (by decide : 8 ≤ 496) _)⟩
  · change reg t 0 = _
    rw [h.result,atByte,BitVec.add_assoc];rfl
  · apply finish e.inputs h.progress
    · rw [← wordRead,← wordRead,effect]
      exact word_roundtrip _ _ _
    · intro x far
      simp only [Memory.read8,away x far]

def trace (base sp conn loc : Address) (rx tx : Quic.DeriveKeys.ARM64.Trace) : Trace :=
  ⟨prefixLog base sp ++ rxLog base conn,rx,txLog base,tx,flagLog base loc ++ restoreLog base (sp-96)⟩

attribute [local irreducible] material Quic.DeriveKeys.reference

theorem enough : 272 + (more base s [] .rx).length = Direction.tx.start := by
  unfold more next
  rw [List.length_append,size]
  rfl

theorem finished (base : Address) (s : State) :
    more base s (more base s [] .rx) .tx = (reference (input (pointers base s) s.mem.read8)).keys :=
  congrArg (fun a => a ++ material (input (pointers base s) s.mem.read8) .tx)
    (List.nil_append (material (input (pointers base s) s.mem.read8) .rx))

theorem complete (e : Entry base s) {x y} {b c : State}
    (head : Path base (saving base s 6) (rxLog base (reg s 19)) t)
    (rx : Call os base t b x) (middle : Path base b (txLog base) c)
    (tx : Call os base c u y)
    (h : Returned base s u .tx done) (eq : done = (reference (input (pointers base s) s.mem.read8)).keys) :
    Run os base s (trace base s.sp (reg s 19) (record (pointers base s)) x y) := by
  subst done
  obtain ⟨w,path,ready,endPtr,post⟩ := flagPath e h
  obtain ⟨out,last,mem,sp,pc,live,ret,regs⟩ := restorePath e ready
  refine ⟨t,b,c,u,out,(prefixPath e).trans head,rfl,rx,middle,rfl,tx,path.trans last,rfl,
    live,pc,sp,ret.trans endPtr,regs,?_⟩
  rw [mem];exact post

theorem equal (os : OS) (base : Address) : EqualAt os base := by
  rintro s t ⟨e,g⟩ ⟨f,j⟩ pub
  obtain ⟨a,head,r⟩ := rxPath e
  obtain ⟨b,head',r'⟩ := rxPath f
  obtain ⟨rx,c,d,ca,cb,h,h'⟩ := pair e f g j pub r r' rfl rfl
  obtain ⟨u,mid,q⟩ := txPath e h
  obtain ⟨v,mid',q'⟩ := txPath f h'
  obtain ⟨tx,l,m,ia,ib,i,i'⟩ := pair e f g j pub q q' enough enough
  refine ⟨_,complete e head ca mid ia i (finished base s),?_⟩
  obtain ⟨sp,conn,idx,left,right,_⟩ := pub
  have same : pointers base s = pointers base t := by simp only [pointers,conn,idx,left,right]
  rw [sp,conn,same]
  exact complete f head' cb mid' ib i' (finished base t)

#print axioms equal
end Quic.InstallKeys.ARM64
