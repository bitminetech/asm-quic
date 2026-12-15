import Proofs.QuicConnFindODCIDARM64Cycle

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

variable {base target : Word} {m : Memory} {s : State} {b : Buffers} {i n : Nat}

variable {u : State}


structure Inputs (u : State) (b : Buffers) (s : State) : Prop extends Preserves u b s where
  cid : s.readReg64 (g 0) = b.cid
  socket : s.readReg64 (g 1) = b.socket
  address : s.readReg64 (g 2) = b.address
  node : s.readReg64 (g 3) = b.node
  size : s.readReg64 (g 10) = u.mem.read64 b.cid

def guardTrace (base : Word) (b : Buffers) :=
  eventsAt base [0,1,2,3,4,5] [⟨.read,b.capacity,8⟩,⟨.read,b.cid,8⟩]

variable {os : OS} {l : Load os.profile} {x : Invocation}

theorem checkSize (e : Entry os l x) (room : 32 ≤ reader.capacity x.cpu.mem (buffers x.cpu)) :
    let b := buffers x.cpu
    ∃ s, Prefix (program l.actualEntry) (l.actualCall+4) x.cpu (guardTrace l.actualEntry b) s ∧
      Ready l.actualEntry (l.actualCall+4) (if 20 < (reader.cid x.cpu.mem b.cid).size then 59 else 6) s ∧
      Inputs x.cpu b s := by
  let b := buffers x.cpu
  let a := (cmpi (rload x.cpu 9 4 0) 9 32).setPC (ip l.actualEntry 3)
  have cap : ¬ (mread x.cpu 4 0).toNat < 32 := by
    have w := sizeWord reader x.cpu.mem b.capacity
    rw [wordRead] at w
    have eq : (mread x.cpu 4 0).toNat = reader.capacity x.cpu.mem b := by
      simpa [mread,Read.capacity,b,buffers] using w
    rw [eq]
    exact Nat.not_lt.mpr room
  have beginCall := execCapacity (readyEntry os l x e) (capacityRead os l x e)
  dsimp only at beginCall
  rw [if_neg cap] at beginCall
  obtain ⟨path,h⟩ := beginCall
  have grant := e.readable ⟨b.cid,x.extents.cid⟩ (by simp [b,Buffers.inputRegions]) 0 8
    (Nat.le_trans (by decide : 0+8 ≤ 32) (Nat.le_trans room e.layout.capacity))
  have ok : a.mem.canRead (a.readReg64 (g 0)) 8 = true := by
    simpa [b,buffers] using grant
  have hx : (mread a 0 0).toNat = (reader.cid x.cpu.mem b.cid).size := by
    have w := sizeWord reader x.cpu.mem b.cid
    rw [wordRead] at w
    change (x.cpu.mem.read64 (b.cid + 0)).toNat = reader.number x.cpu.mem b.cid 8
    simpa using w
  have rest := execLength (s := a) h ok
  dsimp only at rest
  rw [hx] at rest
  obtain ⟨path',last⟩ := rest
  refine ⟨_,path.append path',last,⟨⟨rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,rfl,rfl,rfl,?_⟩⟩
  · intro j high
    have n9 : j ≠ 9#5 := by intro eq; subst j; revert high; decide
    have n10 : j ≠ 10#5 := by intro eq; subst j; revert high; decide
    simp [a,rload,cmpi,g,State.setPC,State.setPState,State.advancePC,State.writeReg64,
      State.writeReg,RegFile.read,RegFile.write,n9,n10]
  · change x.cpu.mem.read64 (b.cid + 0) = x.cpu.mem.read64 b.cid
    simp

def headerTrace (base : Word) (b : Buffers) :=
  eventsAt base [6,7,8,9] [⟨.read,b.node+920,8⟩,⟨.read,b.node+912,8⟩,⟨.read,b.socket,8⟩]

theorem wordNat (m : Memory) (p : Word) : m.read64 p = BitVec.ofNat 64 (reader.number m p 8) :=
  (wordRead m p).symm

theorem readTable (e : Entry os l x) (h : Ready l.actualEntry (l.actualCall+4) 6 s)
    (f : Inputs x.cpu (buffers x.cpu) s) :
    let b := buffers x.cpu
    ∃ t, Prefix (program l.actualEntry) (l.actualCall+4) s (headerTrace l.actualEntry b) t ∧
      Cursor l.actualEntry (l.actualCall+4) x.cpu b 0 (reader.count x.cpu.mem b) t := by
  let b := buffers x.cpu
  have space : 1480 ≤ x.extents.node := by
    have fits := e.layout.tableFits
    rw [e.layout.table,ConnAt.slotOffset,ConnAt.tableOffset] at fits
    omega
  have region : (⟨b.node,x.extents.node⟩ : Quic.Baseline.Region) ∈
      (buffers x.cpu).inputRegions x.extents := by simp [b,Buffers.inputRegions]
  have count := e.readable _ region 920 8 (by dsimp; omega)
  have table := e.readable _ region 912 8 (by dsimp; omega)
  have socket := e.readable ⟨b.socket,8⟩ (by simp [b,Buffers.inputRegions]) 0 8 (show 0+8 ≤ 8 by decide)
  obtain ⟨t6,h7⟩ := stepLoad64 ⟨6,by decide⟩ 11 3 920 h rfl
    (by rw [f.mem,f.node]; exact count)
  let a := rload s 11 3 920
  have loc : (rload s 11 3 920).readReg64 (g 3) = b.node := f.node
  obtain ⟨t7,h8⟩ := stepLoad64 ⟨7,by decide⟩ 12 3 912 h7 rfl
    (by rw [loc]; exact (show s.mem.canRead (b.node + 912) 8 = true by rw [f.mem]; exact table))
  let d := rload a 12 3 912
  obtain ⟨t8,h9⟩ := stepAddReg ⟨8,by decide⟩ 12 3 12 h8 rfl
  let q := rwrite d 12 (d.readReg64 (g 3) + d.readReg64 (g 12))
  have ptr : q.readReg64 (g 1) = b.socket := f.socket
  obtain ⟨t9,last⟩ := stepLoad64 (s := q) ⟨9,by decide⟩ 1 1 0 h9 rfl
    (by rw [ptr]; exact (show s.mem.canRead (b.socket + 0) 8 = true by rw [f.mem]; exact socket))
  let t := rload q 1 1 0
  have eqTable : x.cpu.mem.read64 (b.node + 912) = BitVec.ofNat 64 ConnAt.tableOffset :=
    (wordNat _ _).trans (congrArg (BitVec.ofNat 64) e.layout.table)
  rw [f.node] at t6
  rw [loc] at t7
  rw [ptr,show b.socket + 0 = b.socket by simp] at t9
  refine ⟨t,t6.append (t7.append (t8.append t9)),last,⟨⟨f.mem,f.stack,f.ambientEq,f.link,f.out,?_⟩,
    f.cid,?_,f.address,f.node,f.size,?_,?_⟩⟩
  · intro j high
    have n1 : j ≠ 1#5 := by intro eq; subst j; revert high; decide
    have n11 : j ≠ 11#5 := by intro eq; subst j; revert high; decide
    have n12 : j ≠ 12#5 := by intro eq; subst j; revert high; decide
    simpa [t,q,d,a,rload,rwrite,g,State.advancePC,State.writeReg64,State.writeReg,
      RegFile.read,RegFile.write,n1,n11,n12] using f.preserved j high
  · change s.mem.read64 (q.readReg64 (g 1) + 0) = x.cpu.mem.read64 b.socket
    rw [f.mem,ptr]; simp
  · change s.mem.read64 (s.readReg64 (g 3) + 920) = BitVec.ofNat 64 (reader.count x.cpu.mem b)
    rw [f.mem,f.node]; exact wordNat _ _
  · change s.readReg64 (g 3) + s.mem.read64 (s.readReg64 (g 3) + 912) = slotAddress b ConnAt.tableOffset 0
    rw [f.node,f.mem,eqTable]
    rfl

end Quic.ConnFindODCID.ARM64
