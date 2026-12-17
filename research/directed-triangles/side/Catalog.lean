import Atlas
import Group00
import Group01
import Group02
import Group03
import Group04
import Group05
import Group06
import Group07
import Group08
import Group09
import Group10

/-! The table proposes relabelings. Its default entry is arbitrary.
Kernel evaluation verifies every proposal on all surviving inputs. -/
namespace Triangle.Strict.Five
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def unused : Entry := ⟨diagram00,id,@reject00⟩

def page00 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram00,(five 3 0 1 4 2),@reject00⟩
            unused)
          (pick w
            ⟨diagram00,(five 4 0 1 3 2),@reject00⟩
            ⟨diagram03,(five 0 1 3 4 2),@reject03⟩
            ⟨diagram02,(five 0 1 4 3 2),@reject02⟩)
          (pick w
            unused
            ⟨diagram02,(five 0 1 3 4 2),@reject02⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram09,(five 0 3 1 4 2),@reject09⟩)
          (pick w
            unused
            ⟨diagram05,(five 0 3 1 4 2),@reject05⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram08,(five 0 3 4 1 2),@reject08⟩
            unused
            ⟨diagram09,(five 0 3 4 1 2),@reject09⟩)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram05,(five 0 4 1 3 2),@reject05⟩)
          (pick w
            unused
            ⟨diagram09,(five 0 4 1 3 2),@reject09⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram24,(five 0 4 3 1 2),@reject24⟩)
          (pick w
            unused
            ⟨diagram24,(five 0 3 4 1 2),@reject24⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram12,(five 0 4 3 1 2),@reject12⟩
            unused
            ⟨diagram16,(five 0 4 3 1 2),@reject16⟩)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram08,(five 0 4 3 1 2),@reject08⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram09,(five 0 4 3 1 2),@reject09⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram12,(five 0 3 4 1 2),@reject12⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram16,(five 0 3 4 1 2),@reject16⟩
            unused))
        (pick v
          (pick w
            ⟨diagram04,(five 3 4 0 2 1),@reject04⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram09,(five 1 3 0 4 2),@reject09⟩)
          (pick w
            unused
            ⟨diagram05,(five 1 3 0 4 2),@reject05⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram31,(five 3 0 1 4 2),@reject31⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram32,(five 3 0 1 4 2),@reject32⟩
            unused
            ⟨diagram33,(five 3 0 1 4 2),@reject33⟩)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram45,(five 1 0 4 3 2),@reject45⟩)
          (pick w
            unused
            ⟨diagram45,(five 0 1 3 4 2),@reject45⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram54,(five 0 1 3 4 2),@reject54⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram55,(five 0 1 3 2 4),@reject55⟩
            unused
            ⟨diagram56,(five 0 1 3 2 4),@reject56⟩)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram26,(five 3 0 2 4 1),@reject26⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram45,(five 0 3 1 4 2),@reject45⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram23,(five 3 4 2 0 1),@reject23⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram08,(five 1 3 4 0 2),@reject08⟩
            unused
            ⟨diagram09,(five 1 3 4 0 2),@reject09⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram32,(five 3 1 0 4 2),@reject32⟩
            unused
            ⟨diagram33,(five 3 1 0 4 2),@reject33⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram34,(five 3 0 1 4 2),@reject34⟩
            unused
            ⟨diagram35,(five 3 0 1 4 2),@reject35⟩)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram26,(five 4 1 2 3 0),@reject26⟩
            unused
            ⟨diagram45,(five 1 4 0 3 2),@reject45⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram66,(five 0 1 3 2 4),@reject66⟩
            unused
            ⟨diagram67,(five 0 1 3 2 4),@reject67⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram57,(five 4 2 3 0 1),@reject57⟩
            unused
            ⟨diagram69,(five 0 1 3 2 4),@reject69⟩)
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram11,(five 3 4 2 0 1),@reject11⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram21,(five 3 4 2 0 1),@reject21⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram15,(five 3 4 2 0 1),@reject15⟩
            unused
            unused)
          unused
          unused))))

theorem covers00 : fitsPage false false .blank page00 = true := by decide +kernel

def page01 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram05,(five 1 4 0 3 2),@reject05⟩)
          (pick w
            unused
            ⟨diagram09,(five 1 4 0 3 2),@reject09⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram45,(five 0 1 4 3 2),@reject45⟩)
          (pick w
            unused
            ⟨diagram45,(five 1 0 3 4 2),@reject45⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram26,(five 4 0 2 3 1),@reject26⟩
            unused
            ⟨diagram45,(five 0 4 1 3 2),@reject45⟩)
          unused))
      (pick u
        (pick v
          unused
          unused
          (pick w
            unused
            ⟨diagram31,(five 4 0 1 3 2),@reject31⟩
            unused))
        (pick v
          unused
          unused
          (pick w
            unused
            ⟨diagram54,(five 0 1 4 3 2),@reject54⟩
            unused))
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram32,(five 4 0 1 3 2),@reject32⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram33,(five 4 0 1 3 2),@reject33⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram55,(five 0 1 4 2 3),@reject55⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram56,(five 0 1 4 2 3),@reject56⟩
            unused))
        (pick v
          (pick w
            ⟨diagram23,(five 4 3 2 0 1),@reject23⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram24,(five 1 4 3 0 2),@reject24⟩)
          (pick w
            unused
            ⟨diagram24,(five 1 3 4 0 2),@reject24⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram54,(five 1 0 3 4 2),@reject54⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram66,(five 1 0 3 2 4),@reject66⟩
            unused
            ⟨diagram67,(five 1 0 3 2 4),@reject67⟩)
          unused))
      (pick u
        (pick v
          unused
          unused
          (pick w
            unused
            ⟨diagram54,(five 1 0 4 3 2),@reject54⟩
            unused))
        unused
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram66,(five 1 0 4 2 3),@reject66⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram67,(five 1 0 4 2 3),@reject67⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram61,(five 3 4 2 1 0),@reject61⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram12,(five 1 4 3 0 2),@reject12⟩
            unused
            ⟨diagram16,(five 1 4 3 0 2),@reject16⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram55,(five 1 0 3 2 4),@reject55⟩
            unused
            ⟨diagram56,(five 1 0 3 2 4),@reject56⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram57,(five 4 2 3 1 0),@reject57⟩
            unused
            ⟨diagram69,(five 1 0 3 2 4),@reject69⟩)
          unused))
      unused
      (pick u
        (pick v
          (pick w
            ⟨diagram21,(five 4 3 2 1 0),@reject21⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram63,(five 3 4 2 1 0),@reject63⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram43,(five 4 3 2 1 0),@reject43⟩
            unused
            unused)
          unused
          unused))))

theorem covers01 : fitsPage false false .send page01 = true := by decide +kernel

def page02 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram08,(five 1 4 3 0 2),@reject08⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram09,(five 1 4 3 0 2),@reject09⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram26,(five 3 1 2 4 0),@reject26⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram45,(five 1 3 0 4 2),@reject45⟩
            unused))
        (pick v
          (pick w
            ⟨diagram11,(five 3 4 2 1 0),@reject11⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram32,(five 4 1 0 3 2),@reject32⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram33,(five 4 1 0 3 2),@reject33⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram66,(five 0 1 4 2 3),@reject66⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram67,(five 0 1 4 2 3),@reject67⟩
            unused))
        (pick v
          (pick w
            ⟨diagram21,(five 4 3 2 0 1),@reject21⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram34,(five 4 0 1 3 2),@reject34⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram35,(five 4 0 1 3 2),@reject35⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram57,(five 3 2 4 0 1),@reject57⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram69,(five 0 1 4 2 3),@reject69⟩
            unused))
        (pick v
          (pick w
            ⟨diagram15,(five 4 3 2 0 1),@reject15⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram12,(five 1 3 4 0 2),@reject12⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram16,(five 1 3 4 0 2),@reject16⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram21,(five 3 4 2 1 0),@reject21⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram55,(five 1 0 4 2 3),@reject55⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram56,(five 1 0 4 2 3),@reject56⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram63,(five 3 4 2 0 1),@reject63⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram57,(five 3 2 4 1 0),@reject57⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram69,(five 1 0 4 2 3),@reject69⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram43,(five 3 4 2 1 0),@reject43⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            ⟨diagram04,(five 3 4 1 2 0),@reject04⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram23,(five 3 4 2 1 0),@reject23⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram15,(five 3 4 2 1 0),@reject15⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram23,(five 4 3 2 1 0),@reject23⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram61,(five 3 4 2 0 1),@reject61⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram43,(five 4 3 2 0 1),@reject43⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram15,(five 4 3 2 1 0),@reject15⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram43,(five 3 4 2 0 1),@reject43⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram40,(five 3 4 2 0 1),@reject40⟩
            unused
            unused)
          unused
          unused))))

theorem covers02 : fitsPage false false .receive page02 = true := by decide +kernel

def page03 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram04,(five 0 1 3 4 2),@reject04⟩
            unused)
          (pick w
            ⟨diagram06,(five 0 1 3 4 2),@reject06⟩
            ⟨diagram07,(five 0 1 3 4 2),@reject07⟩
            unused)
          (pick w
            unused
            ⟨diagram05,(five 0 1 3 4 2),@reject05⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram13,(five 0 1 3 4 2),@reject13⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram10,(five 3 0 1 2 4),@reject10⟩
            unused
            unused)
          (pick w
            ⟨diagram20,(five 0 3 1 4 2),@reject20⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram15,(five 0 1 4 3 2),@reject15⟩
            unused)
          (pick w
            ⟨diagram14,(five 0 1 4 3 2),@reject14⟩
            ⟨diagram17,(five 0 1 4 3 2),@reject17⟩
            unused)
          (pick w
            unused
            ⟨diagram16,(five 0 1 4 3 2),@reject16⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram27,(five 0 1 3 4 2),@reject27⟩
            unused
            unused)
          unused)
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram23,(five 0 1 4 3 2),@reject23⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram24,(five 0 1 4 3 2),@reject24⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram25,(five 0 3 4 1 2),@reject25⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram13,(five 1 0 3 4 2),@reject13⟩
            unused
            unused)
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram13,(five 3 0 1 2 4),@reject13⟩
            unused
            unused)
          (pick w
            ⟨diagram42,(five 0 1 3 2 4),@reject42⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram46,(five 0 1 3 4 2),@reject46⟩
            unused
            unused)
          unused)
        unused
        unused)
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram46,(five 0 3 1 2 4),@reject46⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            ⟨diagram10,(five 3 1 0 2 4),@reject10⟩
            unused
            unused)
          (pick w
            ⟨diagram20,(five 1 3 0 4 2),@reject20⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram13,(five 3 1 0 2 4),@reject13⟩
            unused
            unused)
          (pick w
            ⟨diagram42,(five 1 0 3 2 4),@reject42⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram18,(five 3 0 1 2 4),@reject18⟩
            unused
            unused)
          (pick w
            ⟨diagram60,(five 0 1 3 2 4),@reject60⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram48,(five 1 4 0 2 3),@reject48⟩
            unused
            unused)
          (pick w
            ⟨diagram49,(five 1 4 0 2 3),@reject49⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram65,(five 0 1 3 2 4),@reject65⟩
            unused
            unused)
          (pick w
            ⟨diagram68,(five 0 1 3 2 4),@reject68⟩
            unused
            unused)
          unused)
        unused)
      (pick u
        (pick v
          (pick w
            ⟨diagram51,(five 3 0 2 1 4),@reject51⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram52,(five 3 0 2 1 4),@reject52⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram53,(five 3 0 2 1 4),@reject53⟩
            unused
            unused)
          unused
          unused))))

theorem covers03 : fitsPage false true .blank page03 = true := by decide +kernel

def page04 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram15,(five 1 0 4 3 2),@reject15⟩
            unused)
          (pick w
            ⟨diagram14,(five 1 0 4 3 2),@reject14⟩
            ⟨diagram17,(five 1 0 4 3 2),@reject17⟩
            unused)
          (pick w
            unused
            ⟨diagram16,(five 1 0 4 3 2),@reject16⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram46,(five 1 0 3 4 2),@reject46⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram48,(five 0 4 1 2 3),@reject48⟩
            unused
            unused)
          (pick w
            ⟨diagram49,(five 0 4 1 2 3),@reject49⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram40,(five 0 1 4 2 3),@reject40⟩
            unused)
          (pick w
            ⟨diagram31,(five 4 0 1 2 3),@reject31⟩
            ⟨diagram41,(five 0 1 4 2 3),@reject41⟩
            unused)
          (pick w
            unused
            ⟨diagram41,(five 0 1 4 3 2),@reject41⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram54,(five 0 1 4 2 3),@reject54⟩
            unused
            unused)
          unused)
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram43,(five 0 1 4 2 3),@reject43⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram44,(five 0 1 4 2 3),@reject44⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram50,(five 0 4 1 2 3),@reject50⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram27,(five 1 0 3 4 2),@reject27⟩
            unused
            unused)
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram65,(five 1 0 3 2 4),@reject65⟩
            unused
            unused)
          (pick w
            ⟨diagram68,(five 1 0 3 2 4),@reject68⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram54,(five 1 0 4 2 3),@reject54⟩
            unused
            unused)
          unused)
        unused
        unused)
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram79,(five 2 3 4 1 0),@reject79⟩
            unused
            unused)
          unused
          unused)))
    unused)

theorem covers04 : fitsPage false true .send page04 = true := by decide +kernel

def page05 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram23,(five 1 0 4 3 2),@reject23⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram24,(five 1 0 4 3 2),@reject24⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram51,(five 3 1 2 0 4),@reject51⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram43,(five 1 0 4 2 3),@reject43⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram44,(five 1 0 4 2 3),@reject44⟩
            unused))
        unused
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram61,(five 0 1 4 2 3),@reject61⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram62,(five 0 1 4 2 3),@reject62⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram64,(five 0 4 1 2 3),@reject64⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram52,(five 3 1 2 0 4),@reject52⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram77,(five 2 3 4 1 0),@reject77⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            ⟨diagram25,(five 1 3 4 0 2),@reject25⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram46,(five 1 3 0 2 4),@reject46⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram53,(five 3 1 2 0 4),@reject53⟩
            unused
            unused)
          unused
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram50,(five 1 4 0 2 3),@reject50⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram79,(five 2 3 4 0 1),@reject79⟩
            unused
            unused)
          unused
          unused)
        unused)
      (pick u
        (pick v
          (pick w
            ⟨diagram64,(five 1 4 0 2 3),@reject64⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram77,(five 2 3 4 0 1),@reject77⟩
            unused
            unused)
          unused
          unused)
        (pick v
          (pick w
            ⟨diagram75,(five 2 3 4 0 1),@reject75⟩
            unused
            unused)
          unused
          unused))))

theorem covers05 : fitsPage false true .receive page05 = true := by decide +kernel

def page06 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram01,(five 3 4 0 1 2),@reject01⟩
            unused)
          (pick w
            ⟨diagram01,(five 4 3 0 1 2),@reject01⟩
            ⟨diagram30,(five 3 4 0 1 2),@reject30⟩
            ⟨diagram09,(five 4 3 0 1 2),@reject09⟩)
          (pick w
            unused
            ⟨diagram09,(five 3 4 0 1 2),@reject09⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram33,(five 3 0 4 1 2),@reject33⟩)
          (pick w
            unused
            ⟨diagram16,(five 3 0 4 1 2),@reject16⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram14,(five 4 0 3 2 1),@reject14⟩
            unused
            ⟨diagram31,(five 3 0 4 1 2),@reject31⟩)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram16,(five 4 0 3 1 2),@reject16⟩)
          (pick w
            unused
            ⟨diagram33,(five 4 0 3 1 2),@reject33⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram44,(five 0 4 3 2 1),@reject44⟩)
          (pick w
            unused
            ⟨diagram44,(five 0 3 4 2 1),@reject44⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram17,(five 4 0 3 2 1),@reject17⟩
            unused
            ⟨diagram41,(five 0 4 3 1 2),@reject41⟩)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram14,(five 3 0 4 2 1),@reject14⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram31,(five 4 0 3 1 2),@reject31⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram17,(five 3 0 4 2 1),@reject17⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram41,(five 0 3 4 1 2),@reject41⟩
            unused))
        (pick v
          (pick w
            ⟨diagram05,(five 3 4 0 2 1),@reject05⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram35,(five 3 1 4 0 2),@reject35⟩)
          (pick w
            unused
            ⟨diagram24,(five 3 1 4 0 2),@reject24⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram39,(five 3 0 1 4 2),@reject39⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram38,(five 3 0 4 1 2),@reject38⟩
            unused
            ⟨diagram39,(five 3 0 4 1 2),@reject39⟩)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram69,(five 4 1 3 2 0),@reject69⟩)
          (pick w
            unused
            ⟨diagram67,(five 3 0 4 2 1),@reject67⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram78,(five 3 0 4 2 1),@reject78⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram74,(five 4 2 3 1 0),@reject74⟩
            unused
            ⟨diagram76,(five 3 0 4 1 2),@reject76⟩)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram27,(five 3 0 2 4 1),@reject27⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram54,(five 3 0 4 1 2),@reject54⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram24,(five 3 4 2 0 1),@reject24⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram19,(five 4 1 3 2 0),@reject19⟩
            unused
            ⟨diagram33,(five 3 4 1 0 2),@reject33⟩)
          unused)
        unused
        (pick v
          unused
          (pick w
            ⟨diagram37,(five 3 4 0 1 2),@reject37⟩
            unused
            ⟨diagram39,(five 3 4 0 1 2),@reject39⟩)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram29,(five 4 1 2 3 0),@reject29⟩
            unused
            ⟨diagram56,(five 4 1 3 2 0),@reject56⟩)
          unused)
        unused
        (pick v
          unused
          (pick w
            ⟨diagram58,(five 4 2 3 0 1),@reject58⟩
            unused
            ⟨diagram76,(five 3 4 0 1 2),@reject76⟩)
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram12,(five 3 4 2 0 1),@reject12⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram16,(five 3 4 2 0 1),@reject16⟩
            unused
            unused)
          unused
          unused))))

theorem covers06 : fitsPage true false .blank page06 = true := by decide +kernel

def page07 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram24,(five 4 1 3 0 2),@reject24⟩)
          (pick w
            unused
            ⟨diagram35,(five 4 1 3 0 2),@reject35⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram67,(five 4 0 3 2 1),@reject67⟩)
          (pick w
            unused
            ⟨diagram69,(five 3 1 4 2 0),@reject69⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram27,(five 4 0 2 3 1),@reject27⟩
            unused
            ⟨diagram54,(five 4 0 3 1 2),@reject54⟩)
          unused))
      (pick u
        (pick v
          unused
          unused
          (pick w
            unused
            ⟨diagram39,(five 4 0 1 3 2),@reject39⟩
            unused))
        (pick v
          unused
          unused
          (pick w
            unused
            ⟨diagram78,(five 4 0 3 2 1),@reject78⟩
            unused))
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram38,(five 4 0 3 1 2),@reject38⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram39,(five 4 0 3 1 2),@reject39⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram74,(five 3 2 4 1 0),@reject74⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram76,(five 4 0 3 1 2),@reject76⟩
            unused))
        (pick v
          (pick w
            ⟨diagram24,(five 4 3 2 0 1),@reject24⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram62,(five 1 4 3 2 0),@reject62⟩)
          (pick w
            unused
            ⟨diagram62,(five 1 3 4 2 0),@reject62⟩
            unused))
        (pick v
          unused
          (pick w
            unused
            unused
            ⟨diagram80,(five 3 1 4 2 0),@reject80⟩)
          unused)
        (pick v
          unused
          (pick w
            ⟨diagram73,(five 4 2 3 1 0),@reject73⟩
            unused
            ⟨diagram80,(five 3 4 1 2 0),@reject80⟩)
          unused))
      (pick u
        (pick v
          unused
          unused
          (pick w
            unused
            ⟨diagram80,(five 4 1 3 2 0),@reject80⟩
            unused))
        unused
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram73,(five 3 2 4 1 0),@reject73⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram80,(five 4 3 1 2 0),@reject80⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram62,(five 3 4 2 1 0),@reject62⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram22,(five 4 1 3 2 0),@reject22⟩
            unused
            ⟨diagram44,(five 4 1 3 2 0),@reject44⟩)
          unused)
        unused
        (pick v
          unused
          (pick w
            ⟨diagram59,(five 4 2 3 1 0),@reject59⟩
            unused
            ⟨diagram78,(five 3 4 1 2 0),@reject78⟩)
          unused))
      unused
      (pick u
        (pick v
          (pick w
            ⟨diagram22,(five 4 3 2 1 0),@reject22⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram44,(five 4 3 2 1 0),@reject44⟩
            unused
            unused)
          unused
          unused))))

theorem covers07 : fitsPage true false .send page07 = true := by decide +kernel

def page08 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram19,(five 3 1 4 2 0),@reject19⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram33,(five 4 3 1 0 2),@reject33⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram29,(five 3 1 2 4 0),@reject29⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram56,(five 3 1 4 2 0),@reject56⟩
            unused))
        (pick v
          (pick w
            ⟨diagram12,(five 4 3 2 0 1),@reject12⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram37,(five 4 3 0 1 2),@reject37⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram39,(five 4 3 0 1 2),@reject39⟩
            unused))
        (pick v
          (pick w
            unused
            ⟨diagram58,(five 3 2 4 0 1),@reject58⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram76,(five 4 3 0 1 2),@reject76⟩
            unused))
        (pick v
          (pick w
            ⟨diagram16,(five 4 3 2 0 1),@reject16⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram22,(five 3 1 4 2 0),@reject22⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram44,(five 3 1 4 2 0),@reject44⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram22,(five 3 4 2 1 0),@reject22⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram59,(five 3 2 4 1 0),@reject59⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram78,(five 4 3 1 2 0),@reject78⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram44,(five 3 4 2 1 0),@reject44⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            ⟨diagram07,(five 3 4 1 2 0),@reject07⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram17,(five 3 4 2 1 0),@reject17⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        (pick v
          (pick w
            ⟨diagram17,(five 4 3 2 1 0),@reject17⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram41,(five 3 4 2 0 1),@reject41⟩
            unused
            unused)
          unused
          unused))))

theorem covers08 : fitsPage true false .receive page08 = true := by decide +kernel

def page09 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram25,(five 3 0 1 2 4),@reject25⟩
            unused)
          (pick w
            ⟨diagram36,(five 4 0 1 2 3),@reject36⟩
            ⟨diagram47,(five 0 3 4 1 2),@reject47⟩
            unused)
          (pick w
            unused
            ⟨diagram45,(five 3 0 1 4 2),@reject45⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram52,(five 0 3 4 1 2),@reject52⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram26,(five 3 0 1 2 4),@reject26⟩
            unused
            unused)
          (pick w
            ⟨diagram49,(five 0 3 4 1 2),@reject49⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram53,(five 0 3 4 2 1),@reject53⟩
            unused)
          (pick w
            ⟨diagram37,(five 4 0 1 2 3),@reject37⟩
            ⟨diagram58,(five 0 3 4 1 2),@reject58⟩
            unused)
          (pick w
            unused
            ⟨diagram56,(five 0 3 4 2 1),@reject56⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram59,(five 0 3 4 2 1),@reject59⟩
            unused
            unused)
          unused)
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram46,(five 3 0 2 4 1),@reject46⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram54,(five 0 3 4 1 2),@reject54⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram45,(five 0 3 4 2 1),@reject45⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram65,(five 3 0 1 4 2),@reject65⟩
            unused
            unused)
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram27,(five 3 0 1 2 4),@reject27⟩
            unused
            unused)
          (pick w
            ⟨diagram68,(five 3 0 1 4 2),@reject68⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram79,(five 4 1 2 3 0),@reject79⟩
            unused
            unused)
          unused)
        unused
        unused)
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram54,(five 3 0 2 4 1),@reject54⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            ⟨diagram28,(five 3 0 1 2 4),@reject28⟩
            unused
            unused)
          (pick w
            ⟨diagram70,(five 1 3 4 2 0),@reject70⟩
            unused
            unused)
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram29,(five 3 0 1 2 4),@reject29⟩
            unused
            unused)
          (pick w
            ⟨diagram72,(five 3 0 1 4 2),@reject72⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          (pick w
            ⟨diagram71,(five 3 0 2 4 1),@reject71⟩
            unused
            unused)
          (pick w
            ⟨diagram72,(five 4 1 2 0 3),@reject72⟩
            unused
            unused)
          unused)
        unused
        unused)
      (pick u
        (pick v
          (pick w
            ⟨diagram55,(five 3 0 2 1 4),@reject55⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram56,(five 3 0 2 1 4),@reject56⟩
            unused
            unused)
          unused
          unused))))

theorem covers09 : fitsPage true true .blank page09 = true := by decide +kernel

def page10 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram64,(five 3 1 2 4 0),@reject64⟩
            unused)
          (pick w
            ⟨diagram38,(five 4 0 1 2 3),@reject38⟩
            ⟨diagram74,(five 1 3 4 2 0),@reject74⟩
            unused)
          (pick w
            unused
            ⟨diagram69,(five 1 3 4 2 0),@reject69⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram77,(five 4 0 2 3 1),@reject77⟩
            unused
            unused)
          unused)
        (pick v
          (pick w
            ⟨diagram66,(five 4 0 2 1 3),@reject66⟩
            unused
            unused)
          (pick w
            ⟨diagram68,(five 4 0 2 1 3),@reject68⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram75,(five 4 0 1 2 3),@reject75⟩
            unused)
          (pick w
            ⟨diagram39,(five 4 0 1 2 3),@reject39⟩
            ⟨diagram76,(five 4 0 1 2 3),@reject76⟩
            unused)
          (pick w
            unused
            ⟨diagram76,(five 4 0 1 3 2),@reject76⟩
            unused))
        (pick v
          unused
          (pick w
            ⟨diagram78,(five 4 0 2 3 1),@reject78⟩
            unused
            unused)
          unused)
        unused)
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram77,(five 4 0 1 2 3),@reject77⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram78,(five 4 0 1 2 3),@reject78⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram67,(five 4 0 2 1 3),@reject67⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram73,(five 1 3 4 2 0),@reject73⟩
            unused
            unused)
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram73,(five 3 1 2 4 0),@reject73⟩
            unused
            unused)
          (pick w
            ⟨diagram81,(five 1 3 2 4 0),@reject81⟩
            unused
            unused)
          unused))
      (pick u
        (pick v
          unused
          (pick w
            ⟨diagram80,(five 4 1 2 3 0),@reject80⟩
            unused
            unused)
          unused)
        unused
        unused)
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram80,(five 2 3 4 1 0),@reject80⟩
            unused
            unused)
          unused
          unused)))
    unused)

theorem covers10 : fitsPage true true .send page10 = true := by decide +kernel

def page11 (d e u v w : Way) : Entry :=
  (pick d
    (pick e
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram50,(five 3 1 2 4 0),@reject50⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram67,(five 1 3 4 2 0),@reject67⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram57,(five 3 1 2 4 0),@reject57⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        (pick v
          (pick w
            unused
            ⟨diagram79,(five 4 0 1 2 3),@reject79⟩
            unused)
          unused
          (pick w
            unused
            ⟨diagram80,(five 4 0 1 2 3),@reject80⟩
            unused))
        unused
        (pick v
          (pick w
            ⟨diagram69,(five 4 0 2 1 3),@reject69⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram59,(five 3 1 2 4 0),@reject59⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        unused
        unused
        (pick v
          (pick w
            ⟨diagram78,(five 2 3 4 1 0),@reject78⟩
            unused
            unused)
          unused
          unused)))
    (pick e
      (pick u
        (pick v
          (pick w
            ⟨diagram47,(five 3 1 2 4 0),@reject47⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram58,(five 3 1 2 4 0),@reject58⟩
            unused
            unused)
          unused
          unused))
      unused
      (pick u
        (pick v
          (pick w
            ⟨diagram74,(five 4 1 2 0 3),@reject74⟩
            unused
            unused)
          unused
          unused)
        unused
        (pick v
          (pick w
            ⟨diagram76,(five 2 3 4 0 1),@reject76⟩
            unused
            unused)
          unused
          unused))))

theorem covers11 : fitsPage true true .receive page11 = true := by decide +kernel

theorem all_faces (a b : Bool) (c d e u v w : Way) :
    Forbidden (face a b c d e u v w) := by
  cases a <;> cases b <;> cases c
  · exact page_forbids covers00 d e u v w
  · exact page_forbids covers01 d e u v w
  · exact page_forbids covers02 d e u v w
  · exact page_forbids covers03 d e u v w
  · exact page_forbids covers04 d e u v w
  · exact page_forbids covers05 d e u v w
  · exact page_forbids covers06 d e u v w
  · exact page_forbids covers07 d e u v w
  · exact page_forbids covers08 d e u v w
  · exact page_forbids covers09 d e u v w
  · exact page_forbids covers10 d e u v w
  · exact page_forbids covers11 d e u v w

end Triangle.Strict.Five
